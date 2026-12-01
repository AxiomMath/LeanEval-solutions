module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group

/-!
# Sylow covering principle for `p`-elements

Two group-theoretic lemmas used for the Sylow 5-subgroups of `B` and `M`:
`exists_conj_mem_of_isPGroup` (every `p`-element is conjugate into a subgroup whose order is the full
`p`-part of `|G|`, by Sylow) and `isPGroup_mem_commutatorSet` (if all elements of such a subgroup are
commutators, so is every `p`-element of `G`).
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- A `p`-element of `G` is conjugate into any subgroup `P` of order the full `p`-part of `|G|`. -/
theorem exists_conj_mem_of_isPGroup [Finite G] {p : ℕ} (hp : p.Prime) (P : Subgroup G) {e m : ℕ}
    (hP : Nat.card P = p ^ e) (hG : Nat.card G = p ^ e * m) (hm : ¬ p ∣ m) {s : G}
    (hs : IsPGroup p (Subgroup.zpowers s)) : ∃ g : G, g⁻¹ * s * g ∈ P := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hPp : IsPGroup p P := IsPGroup.of_card hP
  obtain ⟨R, hR⟩ := hPp.exists_le_sylow
  have hfac : (Nat.card G).factorization p = e := by
    have hm0 : m ≠ 0 := by rintro rfl; simp at hG; exact Nat.card_pos.ne' hG
    rw [hG, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0, Finsupp.add_apply,
      hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hm]
    simp
  have hRP : (R : Subgroup G) = P := by
    symm
    apply Subgroup.eq_of_le_of_card_ge hR
    rw [hP, Sylow.card_eq_multiplicity, hfac]
  obtain ⟨Q, hQ⟩ := hs.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G R Q
  refine ⟨g, ?_⟩
  have hsQ : s ∈ (Q : Subgroup G) := hQ (Subgroup.mem_zpowers s)
  rw [← hg, Sylow.coe_subgroup_smul, hRP, Subgroup.mem_smul_pointwise_iff_exists] at hsQ
  obtain ⟨t, ht, hts⟩ := hsQ
  have : g⁻¹ * s * g = t := by
    have h : (MulAut.conj g) t = s := hts
    rw [MulAut.conj_apply] at h
    rw [← h]
    group
  rw [this]
  exact ht

/-- Every element of `P` a commutator, and `P` a Sylow-type subgroup: all `p`-elements are
commutators. -/
theorem isPGroup_mem_commutatorSet [Finite G] {p : ℕ} (hp : p.Prime) (P : Subgroup G) {e m : ℕ}
    (hP : Nat.card P = p ^ e) (hG : Nat.card G = p ^ e * m) (hm : ¬ p ∣ m)
    (hcomm : ∀ y ∈ P, y ∈ commutatorSet G) {s : G} (hs : IsPGroup p (Subgroup.zpowers s)) :
    s ∈ commutatorSet G := by
  obtain ⟨g, hg⟩ := exists_conj_mem_of_isPGroup hp P hP hG hm hs
  obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.1 (hcomm _ hg)
  refine mem_commutatorSet_iff.2 ⟨g * a * g⁻¹, g * b * g⁻¹, ?_⟩
  have e : s = g * (g⁻¹ * s * g) * g⁻¹ := by group
  rw [e, ← hab]
  simp only [commutatorElement_def]
  group

end CFSG.LeanEval.Ore
