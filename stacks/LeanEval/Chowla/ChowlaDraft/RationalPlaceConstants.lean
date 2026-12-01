module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.RationalPlaceResidue
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Full constant field via a rational place

A function field with a rational place (residue field of cardinality `q`) has `F` as its full constant field; includes the valuation of algebraic constants.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open scoped Polynomial RatFunc
noncomputable section

/-- A valuation is trivial on nonzero elements algebraic over a finite scalar field. -/
theorem valuation_eq_one_of_isAlgebraic
    {k K Γ : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x : K}
    (hx : IsAlgebraic k x) (hx0 : x≠0) : v x=1 := by
  let E := IntermediateField.adjoin k ({x} : Set K)
  let : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let : Finite E := Module.finite_of_finite k
  let x' : E := ⟨x,IntermediateField.subset_adjoin k {x} (Set.mem_singleton x)⟩
  have hx' : x'≠0 := fun h => hx0 (congrArg Subtype.val h)
  exact FiniteField.valuation_algebraMap_eq_one v x' hx'

/-- Equal finite residue and scalar cardinalities force every algebraic constant to be scalar. -/
theorem isFullConstantField_of_residue_card
    {k K Γ : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    (hcard : Nat.card (IsLocalRing.ResidueField v.valuationSubring)=Nat.card k) :
    FunctionField.IsFullConstantField k K := by
  have hvk (c : k) : v (algebraMap k K c)≤1 := by
    by_cases hc : c=0
    · simp [hc]
    · exact le_of_eq (FiniteField.valuation_algebraMap_eq_one v c hc)
  let cv : k →+* v.valuationSubring := (algebraMap k K).codRestrict v.valuationSubring hvk
  let ρ : k →+* IsLocalRing.ResidueField v.valuationSubring :=
    (IsLocalRing.residue v.valuationSubring).comp cv
  let : Finite (IsLocalRing.ResidueField v.valuationSubring) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.ne_of_gt Nat.card_pos)
  let := Fintype.ofFinite k
  let := Fintype.ofFinite (IsLocalRing.ResidueField v.valuationSubring)
  have hs : Function.Surjective ρ :=
    ((Fintype.bijective_iff_injective_and_card ρ).mpr ⟨ρ.injective,by
      simpa only [Nat.card_eq_fintype_card] using hcard.symm⟩).2
  refine ⟨fun x hx => ?_⟩
  have hvx : v x≤1 := by
    by_cases hx0 : x=0
    · simp [hx0]
    · exact le_of_eq (valuation_eq_one_of_isAlgebraic v hx hx0)
  let x' : v.valuationSubring := ⟨x,hvx⟩
  obtain ⟨c,hc⟩ := hs (IsLocalRing.residue v.valuationSubring x')
  have hm : IsLocalRing.residue v.valuationSubring (x'-cv c)=0 := by
    rw [map_sub]
    change IsLocalRing.residue v.valuationSubring x'-ρ c=0
    rw [hc,sub_self]
  have hvdiff : v (x-algebraMap k K c)<1 :=
    (v.mem_maximalIdeal_iff).mp ((IsLocalRing.residue_eq_zero_iff _).mp hm)
  by_cases hxc : x-algebraMap k K c=0
  · exact ⟨c,sub_eq_zero.mp hxc⟩
  · have hval := valuation_eq_one_of_isAlgebraic v (hx.sub (isAlgebraic_algebraMap c)) hxc
    rw [hval] at hvdiff
    exact (lt_irrefl _ hvdiff).elim

open FunctionField FunctionField.Chart
variable (k K : Type*) [Field k] [Finite k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

/-- An actual rational coordinate place forces finite constants to be the full constant field. -/
theorem isFullConstantField_of_rational_place
    (P : PlaceA k K) (hP : placeDegree k K P=1) : IsFullConstantField k K := by
  exact isFullConstantField_of_residue_card (placeValuation k K P)
    (card_rational_placeValuation_residue k K P hP)

end
end ChowlaAndTwinPrimeOverFqT
