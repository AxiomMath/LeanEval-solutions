module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Frobenius relations at a place

A Frobenius-power relation among functions is transferred to the residue field of a place, yielding vanishing of the relevant function at that place.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators

/-- Over a finite residue field, raising one factor to its cardinality preserves
any vanishing linear relation after reduction. -/
theorem finiteResidue_frobenius_relation
    {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Finite (IsLocalRing.ResidueField R)] [Fintype ι]
    (f A : ι → R) (hrel : ∑ i, f i*A i=0) :
    (∑ i, f i^(Nat.card (IsLocalRing.ResidueField R))*A i) ∈
      IsLocalRing.maximalIdeal R := by
  classical
  let := Fintype.ofFinite (IsLocalRing.ResidueField R)
  apply (IsLocalRing.residue_eq_zero_iff _).mp
  rw [map_sum]
  simp only [map_mul,map_pow,Nat.card_eq_fintype_card,FiniteField.pow_card]
  simpa only [map_sum,map_mul,map_zero] using congrArg (IsLocalRing.residue R) hrel

/-- The resulting relation vanishes at an actual valued-field place. -/
theorem valuation_frobenius_relation_lt_one
    {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [Fintype ι] (f A : ι → K) (hf : ∀ i, v (f i)≤1) (hA : ∀ i, v (A i)≤1)
    (hrel : ∑ i, f i*A i=0) :
    v (∑ i, f i^(Nat.card (IsLocalRing.ResidueField v.valuationSubring))*A i)<1 := by
  classical
  let f' : ι → v.valuationSubring := fun i => ⟨f i,hf i⟩
  let A' : ι → v.valuationSubring := fun i => ⟨A i,hA i⟩
  have hrel' : ∑ i, f' i*A' i=0 := by
    apply Subtype.ext
    simpa [f',A'] using hrel
  have h := finiteResidue_frobenius_relation f' A' hrel'
  have hv := (v.mem_maximalIdeal_iff).mp h
  simpa [f',A'] using hv

/-- Every root of a function vanishing at the place also vanishes there. -/
theorem valuation_lt_one_of_pow_lt_one
    {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {u : K} {r : ℕ} (h : v (u^r)<1) : v u<1 := by
  rw [map_pow] at h
  by_contra hu
  exact (not_le_of_gt h) (one_le_pow₀ (le_of_not_gt hu))

end ChowlaAndTwinPrimeOverFqT
