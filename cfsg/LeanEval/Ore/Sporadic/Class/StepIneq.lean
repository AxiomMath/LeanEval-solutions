module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Tactic.Group

/-!
# Counting lemma for a stabiliser step

If `ts ⊆ K` have pairwise distinct images of `x`, then `|ts| · |K ∩ Stab x| ≤ |K|`, and in case
of equality every element of `K` moves `x` to the image of some `t ∈ ts`.
-/

public section

namespace CFSG.LeanEval.Ore.Class

open scoped Classical

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]

/-- `Nat.card` of a subgroup as a filtered `Finset` card. -/
theorem nat_card_subgroup_eq (H : Subgroup G) :
    Nat.card H = (Finset.univ.filter fun h : G => h ∈ H).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Counting step: pairwise distinct images `t • x` of `ts ⊆ K` give
`|ts| · |K ∩ Stab x| ≤ |K|`; on equality every `h ∈ K` equals `t * s` with `t ∈ ts`, `s ∈ Stab x`. -/
theorem step_ineq (K : Subgroup G) (x : X) (ts : Finset G) (hts : ∀ t ∈ ts, t ∈ K)
    (hinj : Set.InjOn (fun t => t • x) (ts : Set G)) :
    ts.card * Nat.card ↥(K ⊓ MulAction.stabilizer G x) ≤ Nat.card K ∧
    (ts.card * Nat.card ↥(K ⊓ MulAction.stabilizer G x) = Nat.card K →
      ∀ h ∈ K, ∃ t ∈ ts, t⁻¹ * h ∈ MulAction.stabilizer G x) := by
  set F : G → Finset G := fun t => Finset.univ.filter fun h => h ∈ K ∧ h • x = t • x with hF
  have hFcard : ∀ t ∈ ts, (F t).card = Nat.card ↥(K ⊓ MulAction.stabilizer G x) := by
    intro t ht
    rw [nat_card_subgroup_eq]
    have : F t = (Finset.univ.filter fun h : G => h ∈ K ⊓ MulAction.stabilizer G x).image
        (fun k => t * k) := by
      ext h
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
      constructor
      · rintro ⟨hK, hx⟩
        refine ⟨t⁻¹ * h, ⟨K.mul_mem (K.inv_mem (hts t ht)) hK, ?_⟩, by group⟩
        rw [mul_smul, hx, inv_smul_smul]
      · rintro ⟨k, ⟨hk, hkx⟩, rfl⟩
        exact ⟨K.mul_mem (hts t ht) hk, by rw [mul_smul, hkx]⟩
    rw [this, Finset.card_image_of_injective _ (mul_right_injective t)]
  have hdisj : (↑ts : Set G).PairwiseDisjoint F := by
    intro t ht t' ht' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro h h1 h2
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (hinj ht ht' (h1.2.symm.trans h2.2))
  have hunion : ts.biUnion F ⊆ Finset.univ.filter fun h : G => h ∈ K := by
    intro h hh
    rw [Finset.mem_biUnion] at hh
    obtain ⟨t, -, ht⟩ := hh
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht.1
  have hcard : (ts.biUnion F).card = ts.card * Nat.card ↥(K ⊓ MulAction.stabilizer G x) := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hFcard, Finset.sum_const, smul_eq_mul]
  refine ⟨?_, fun heq => ?_⟩
  · rw [nat_card_subgroup_eq K, ← hcard]; exact Finset.card_le_card hunion
  · have hEq : ts.biUnion F = Finset.univ.filter fun h : G => h ∈ K := by
      apply Finset.eq_of_subset_of_card_le hunion
      rw [hcard, heq, nat_card_subgroup_eq K]
    intro h hh
    have : h ∈ ts.biUnion F := by rw [hEq]; simpa using hh
    rw [Finset.mem_biUnion] at this
    obtain ⟨t, ht, hht⟩ := this
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hht
    refine ⟨t, ht, ?_⟩
    rw [MulAction.mem_stabilizer_iff, mul_smul, hht.2, inv_smul_smul]

end CFSG.LeanEval.Ore.Class
