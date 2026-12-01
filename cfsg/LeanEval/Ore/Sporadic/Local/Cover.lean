module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Covering `G` by commutator-closed pieces

General principles for proving `commutatorSet G = univ`: it suffices that a family of subgroups
consists of commutators (`commutatorSet_eq_univ_of_cover`), or that each centraliser of a
prime-order element does (`commutatorSet_eq_univ_of_centralizer` and its representative form
`…_reps`), since every non-trivial element has a prime-order power commuting with it.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- The set of commutators is closed under conjugation. -/
theorem commutatorSet_conj_mem {g : G} (h : g ∈ commutatorSet G) (x : G) :
    x * g * x⁻¹ ∈ commutatorSet G := by
  obtain ⟨a, b, rfl⟩ := mem_commutatorSet_iff.1 h
  refine mem_commutatorSet_iff.2 ⟨x * a * x⁻¹, x * b * x⁻¹, ?_⟩
  simp only [commutatorElement_def]; group

/-- An element is a commutator if a conjugate of it is. -/
theorem mem_commutatorSet_of_conj {g : G} (x : G) (h : x * g * x⁻¹ ∈ commutatorSet G) :
    g ∈ commutatorSet G := by
  have := commutatorSet_conj_mem h x⁻¹
  have e : x⁻¹ * (x * g * x⁻¹) * x⁻¹⁻¹ = g := by group
  rwa [e] at this

/-- L0: covering by subgroups consisting of commutators, up to conjugacy. -/
theorem commutatorSet_eq_univ_of_cover {ι : Type*} (H : ι → Subgroup G)
    (hH : ∀ j, (H j : Set G) ⊆ commutatorSet G)
    (hc : ∀ g : G, ∃ j x, x * g * x⁻¹ ∈ H j) : commutatorSet G = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨j, x, hx⟩ := hc g
  exact mem_commutatorSet_of_conj x (hH j hx)

/-- The identity is a commutator. -/
theorem one_mem_commutatorSet : (1 : G) ∈ commutatorSet G :=
  mem_commutatorSet_iff.2 ⟨1, 1, by simp⟩

/-- Prime-order-element form. -/
theorem commutatorSet_eq_univ_of_centralizer [Finite G]
    (h : ∀ t : G, (orderOf t).Prime →
      (Subgroup.centralizer {t} : Set G) ⊆ commutatorSet G) :
    commutatorSet G = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  by_cases hg : g = 1
  · exact hg ▸ one_mem_commutatorSet
  have hord : orderOf g ≠ 1 := by simpa using hg
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hord
  set t := g ^ (orderOf g / p) with ht
  have hto : orderOf t = p := by
    obtain ⟨k, hk⟩ := hpd
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · have := orderOf_pos g
        rw [mul_zero] at hk; omega
      · exact h
    have hd : orderOf g / p = k := by rw [hk, Nat.mul_div_cancel_left _ hp.pos]
    rw [ht, hd, orderOf_pow' _ hk0.ne', Nat.gcd_eq_right ⟨p, by rw [hk, mul_comm]⟩, hk,
      Nat.mul_div_cancel _ hk0]
  apply h t (hto ▸ hp)
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
  intro y hy
  rw [Set.mem_singleton_iff.1 hy, ht]
  exact (Commute.pow_left (Commute.refl g) _).eq

/-- Conjugation-closed form: only a list `T` of representatives of prime-order classes needed. -/
theorem commutatorSet_eq_univ_of_centralizer_reps [Finite G] (T : Set G)
    (hT : ∀ t : G, (orderOf t).Prime → ∃ s ∈ T, IsConj s t)
    (h : ∀ t ∈ T, (orderOf t).Prime →
      (Subgroup.centralizer {t} : Set G) ⊆ commutatorSet G) :
    commutatorSet G = Set.univ := by
  apply commutatorSet_eq_univ_of_centralizer
  intro t ht g hg
  obtain ⟨s, hsT, hst⟩ := hT t ht
  obtain ⟨c, hc⟩ := isConj_iff.1 hst
  have hs : orderOf s = orderOf t := by
    have := orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective s
    rw [← hc]; simpa [MulAut.conj_apply] using this.symm
  have hg' : c⁻¹ * g * c ∈ (Subgroup.centralizer {s} : Set G) := by
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    have := (Subgroup.mem_centralizer_iff.1 hg) t (by simp)
    rw [← hc] at this
    have e : s * (c⁻¹ * g * c) = c⁻¹ * (c * s * c⁻¹ * g) * c := by group
    have e2 : (c⁻¹ * g * c) * s = c⁻¹ * (g * (c * s * c⁻¹)) * c := by group
    rw [e, e2, this]
  exact mem_commutatorSet_of_conj c⁻¹ (by simpa using h s hsT (hs ▸ ht) hg')

end CFSG.LeanEval.Ore
