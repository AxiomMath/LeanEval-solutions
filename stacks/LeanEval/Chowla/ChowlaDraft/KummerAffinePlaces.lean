module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KummerCoverPointCount
public import LeanEval.Chowla.ChowlaDraft.KummerIntegralEvaluation
public import LeanEval.Chowla.ChowlaDraft.KummerRationalPlaceFiniteness

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Affine points as rational places of the Kummer cover

Affine solutions of the Kummer equation give distinct degree-one places, so affine point counts are bounded by rational place counts.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial FunctionField FunctionField.Chart
noncomputable section
variable {k ι : Type*} [Field k] [Fintype ι] (D : KummerCoverData k ι)

/-- Every genuine affine point determines an actual finite coordinate place. -/
def kummerAffinePlace (z : KummerAffinePoint D) : PlaceA k (KummerCover D) :=
  Sum.inl ⟨kummerIntegralPointIdeal D z,(kummerIntegralPointIdeal_isMaximal D z).isPrime,
    kummerIntegralPointIdeal_ne_bot D z⟩

/-- The actual place is rational since its actual residue quotient is the ground field. -/
theorem kummerAffinePlace_degree (z : KummerAffinePoint D) :
    placeDegree k (KummerCover D) (kummerAffinePlace D z)=1 := by
  change Module.finrank k (ringOfIntegers k (KummerCover D) ⧸ kummerIntegralPointIdeal D z)=1
  rw [(kummerIntegralPointQuotient D z).toLinearEquiv.finrank_eq,Module.finrank_self]

/-- Distinct genuine affine solutions determine distinct actual finite places. -/
theorem kummerAffinePlace_injective : Function.Injective (kummerAffinePlace D) := by
  intro z w h
  apply kummerIntegralPointIdeal_injective D
  exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (Sum.inl.inj h)

/-- The actual affine-to-rational-place embedding. -/
def kummerAffineRationalPlaceEmbedding :
    KummerAffinePoint D ↪ {P : PlaceA k (KummerCover D) | placeDegree k (KummerCover D) P=1} where
  toFun z := ⟨kummerAffinePlace D z,kummerAffinePlace_degree D z⟩
  inj' := fun _ _ h => kummerAffinePlace_injective D (congrArg Subtype.val h)

/-- Actual affine cardinality is at most actual rational-place cardinality when the latter is finite. -/
theorem kummerAffine_card_le_rational_places_of_finite
    (hfin : {P : PlaceA k (KummerCover D) | placeDegree k (KummerCover D) P=1}.Finite) :
    Nat.card (KummerAffinePoint D) ≤
      {P : PlaceA k (KummerCover D) | placeDegree k (KummerCover D) P=1}.ncard := by
  let := hfin.to_subtype
  exact Nat.card_le_card_of_injective (kummerAffineRationalPlaceEmbedding D)
    (kummerAffineRationalPlaceEmbedding D).injective

variable [Finite k]

/-- Over every finite base field, genuine affine points are bounded by all actual rational places. -/
theorem kummerAffine_card_le_rational_places :
    Nat.card (KummerAffinePoint D) ≤
      {P : PlaceA k (KummerCover D) | placeDegree k (KummerCover D) P=1}.ncard :=
  kummerAffine_card_le_rational_places_of_finite D (kummer_finite_rational_places D)

/-- The actual affine Kummer count satisfies the uniform square-field estimate.
No genus, full-constant-field, normalization, or injection certificate is assumed. -/
theorem kummerAffinePoint_card_le (p n : ℕ) [Fact p.Prime] [CharP k p]
    (hcard : Nat.card k=(p^n)^2)
    (hr : (D.m^2*(∑ i, D.exponent i)+3)^2 < p^n) :
    Nat.card (KummerAffinePoint D) ≤
      Nat.card k + (2*(D.m^2*(∑ i, D.exponent i)+1)+1)*p^n := by
  have : ExpChar (KummerCover D) p := ExpChar.of_injective_algebraMap' k p
  have hcard' : Nat.card k=p^n*p^n := by simpa only [pow_two] using hcard
  have hr' : (D.genusAllowance+2)^2 < p^n := by
    simpa only [KummerCoverData.genusAllowance, Nat.add_assoc] using hr
  exact (kummerAffine_card_le_rational_places D).trans
    (D.ncard_rational_places_le p n hcard' hr')

end
end ChowlaAndTwinPrimeOverFqT
