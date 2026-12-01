module

public import LeanEval.Ore.Sporadic.Local.Cover
public import LeanEval.Ore.Sporadic.Local.Sylow
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Priority covering: Sylow 2-subgroup first, then smallest odd prime

Refinement of `Cover`: `commutatorSet_eq_univ_of_prio` handles all 2-elements inside a subgroup
`H₂` containing a Sylow 2-subgroup, and every other element inside the centraliser of a class
representative of its power of order `p`, `p` the smallest odd prime dividing its order.
-/

public section

namespace CFSG.LeanEval.Ore

open scoped Pointwise

variable {G : Type*} [Group G]

/-- Every 2-element is conjugate into a subgroup containing a Sylow 2-subgroup. -/
theorem exists_conj_mem_of_two_power [Finite G] {H₂ : Subgroup G}
    (hsyl : ∃ P : Sylow 2 G, (P : Subgroup G) ≤ H₂) {g : G} {k : ℕ}
    (hk : orderOf g = 2 ^ k) : ∃ x : G, x * g * x⁻¹ ∈ H₂ := by
  obtain ⟨P, hP⟩ := hsyl
  have hpg : IsPGroup 2 (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])
  obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G Q P
  refine ⟨x, hP ?_⟩
  have hg : g ∈ (Q : Subgroup G) := hQ (Subgroup.mem_zpowers g)
  have : MulAut.conj x • g ∈ MulAut.conj x • (Q : Subgroup G) :=
    Subgroup.smul_mem_pointwise_smul _ _ _ hg
  rw [← Sylow.coe_subgroup_smul, hx] at this
  simpa [MulAut.conj_apply] using this

/-- L0′ (priority covering). 2-elements are handled inside `H₂ ⊇` a Sylow 2-subgroup; an element
whose order has an odd prime factor is handled in `C(t)` for `t` a representative of the class of
its power of order `p`, `p` the *smallest* odd prime dividing its order. -/
theorem commutatorSet_eq_univ_of_prio [Finite G] (H₂ : Subgroup G)
    (hsyl : ∃ P : Sylow 2 G, (P : Subgroup G) ≤ H₂)
    (h2 : ∀ g ∈ H₂, (∃ k, orderOf g = 2 ^ k) → g ∈ commutatorSet G)
    (T : ℕ → Set G)
    (hT : ∀ p, p.Prime → p ≠ 2 → ∀ s : G, orderOf s = p → ∃ t ∈ T p, IsConj t s)
    (hodd : ∀ p, p.Prime → p ≠ 2 → ∀ t ∈ T p, orderOf t = p →
      ∀ g ∈ Subgroup.centralizer {t}, t ∈ Subgroup.zpowers g →
        (∀ q, q.Prime → q ≠ 2 → q < p → ¬ q ∣ orderOf g) → g ∈ commutatorSet G) :
    commutatorSet G = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun g => ?_
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  by_cases hex : ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ orderOf g
  · -- odd case: smallest odd prime
    set p := Nat.find hex with hpdef
    obtain ⟨hp, hp2, hpd⟩ := Nat.find_spec hex
    have hmin : ∀ q, q.Prime → q ≠ 2 → q < p → ¬ q ∣ orderOf g := fun q hq hq2 hlt hqd =>
      Nat.find_min hex hlt ⟨hq, hq2, hqd⟩
    set s := g ^ (orderOf g / p) with hs
    have hso : orderOf s = p := orderOf_pow_div_prime hp hpd hfin
    obtain ⟨t, htT, hts⟩ := hT p hp hp2 s hso
    obtain ⟨c, hc⟩ := isConj_iff.1 hts
    -- hc : c * t * c⁻¹ = s
    set g' := c⁻¹ * g * c with hg'
    have hto : orderOf t = p := by
      have := orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective t
      rw [← hso, ← hc]; simpa [MulAut.conj_apply] using this.symm
    have hog' : orderOf g' = orderOf g := by
      have := orderOf_injective (MulAut.conj c⁻¹).toMonoidHom (MulAut.conj c⁻¹).injective g
      simpa [MulAut.conj_apply, hg'] using this
    have htpow : g' ^ (orderOf g / p) = t := by
      have e : g' ^ (orderOf g / p) = c⁻¹ * s * c := by
        have h := map_pow (MulAut.conj c⁻¹) g (orderOf g / p)
        simp only [MulAut.conj_apply, inv_inv] at h
        rw [hg', hs, ← h]
      rw [e, ← hc]; group
    have hmem : t ∈ Subgroup.zpowers g' :=
      Subgroup.mem_zpowers_iff.2 ⟨((orderOf g / p : ℕ) : ℤ), by rw [zpow_natCast]; exact htpow⟩
    have hcent : g' ∈ Subgroup.centralizer {t} := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff.1 hy, ← htpow]
      exact ((Commute.refl g').pow_left _).eq
    have := hodd p hp hp2 t htT hto g' hcent hmem (by rw [hog']; exact hmin)
    have e : c * g' * c⁻¹ = g := by rw [hg']; group
    exact e ▸ commutatorSet_conj_mem this c
  · -- 2-element case
    push Not at hex
    have hk :=
      Nat.eq_prime_pow_of_unique_prime_dvd hfin.orderOf_pos.ne' fun {d} hd hdd => by
        by_contra hne; exact hex d hd hne hdd
    obtain ⟨x, hx⟩ := exists_conj_mem_of_two_power hsyl hk
    have hk' : orderOf (x * g * x⁻¹) = 2 ^ (orderOf g).primeFactorsList.length := by
      have := orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective g
      rw [← hk]; simpa [MulAut.conj_apply] using this
    exact mem_commutatorSet_of_conj x (h2 _ hx ⟨_, hk'⟩)

end CFSG.LeanEval.Ore
