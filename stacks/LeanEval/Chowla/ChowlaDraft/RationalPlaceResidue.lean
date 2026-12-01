module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.FunctionField.Divisor
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.LocalResidue

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! The residue cardinality of an actual coordinate-place valuation. -/
namespace ChowlaAndTwinPrimeOverFqT
open scoped Polynomial RatFunc WithZero Classical
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
noncomputable section

/-- The actual valuation-ring residue at a height-one prime is its ideal quotient field. -/
def heightOneValuationResidueEquivQuotient {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) :
    IsLocalRing.ResidueField (v.valuation K).valuationSubring ≃+* (R ⧸ v.asIdeal) := by
  let e : IsLocalRing.ResidueField (valuationSubringAtPrime K v) ≃+* v.asIdeal.ResidueField :=
    (IsLocalRing.ResidueField.mapEquiv (localizationAlgEquiv (K := K) v).toRingEquiv).symm
  let q : (R ⧸ v.asIdeal) ≃+* v.asIdeal.ResidueField :=
    RingEquiv.ofBijective (algebraMap (R ⧸ v.asIdeal) v.asIdeal.ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField v.asIdeal)
  have he := e.trans q.symm
  rw [valuationSubringAtPrime_eq_valuationSubring] at he
  exact he

open FunctionField FunctionField.Chart
variable (k K : Type*) [Field k] [Field K]
  [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]

/-- The actual residue-field cardinality is the constant-field cardinality to the place degree. -/
theorem card_placeValuation_residue (v : PlaceA k K) :
    Nat.card (IsLocalRing.ResidueField (placeValuation k K v).valuationSubring) =
      Nat.card k ^ placeDegree k K v := by
  cases v with
  | inl v =>
      change Nat.card (IsLocalRing.ResidueField (v.valuation K).valuationSubring) =
        Nat.card k ^ Module.finrank k (ringOfIntegers k K ⧸ v.asIdeal)
      rw [Nat.card_congr (heightOneValuationResidueEquivQuotient (K := K) v).toEquiv]
      exact Module.natCard_eq_pow_finrank
  | inr v =>
      change Nat.card (IsLocalRing.ResidueField (v.valuation K).valuationSubring) =
        Nat.card k ^ Module.finrank k (infiniteIntegers k K ⧸ v.asIdeal)
      rw [Nat.card_congr (heightOneValuationResidueEquivQuotient (K := K) v).toEquiv]
      exact Module.natCard_eq_pow_finrank

/-- Rational places have exactly the constant-field residue cardinality. -/
theorem card_rational_placeValuation_residue (v : PlaceA k K) (hv : placeDegree k K v=1) :
    Nat.card (IsLocalRing.ResidueField (placeValuation k K v).valuationSubring) = Nat.card k := by
  rw [card_placeValuation_residue,hv,pow_one]

/-- Every coordinate-place residue is finite over finite constants. -/
instance finite_placeValuation_residue [Finite k] (v : PlaceA k K) :
    Finite (IsLocalRing.ResidueField (placeValuation k K v).valuationSubring) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_placeValuation_residue]
  exact pow_ne_zero _ (Nat.ne_of_gt Nat.card_pos)

end
end ChowlaAndTwinPrimeOverFqT
