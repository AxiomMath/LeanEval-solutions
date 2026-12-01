module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KloostermanIntegralEvaluation
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.FunctionField.Divisor

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Affine points as rational places of the Kloosterman cover

Each unit affine solution gives a degree-one place of the cover; this is injective, so affine point counts are bounded by the number of rational places.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial FunctionField FunctionField.Chart
noncomputable section
variable (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
variable (a b c : k) [NeZero a]

/-- The finite coordinate place belonging to an actual unit affine solution. -/
def kloostermanAffinePlace (z : KloostermanAffinePoint k p a b c) :
    PlaceA k (KloostermanCover p a b c) :=
  Sum.inl ⟨kloostermanIntegralPointIdeal k p a b c z,
    (kloostermanIntegralPointIdeal_isMaximal k p a b c z).isPrime,
    kloostermanIntegralPointIdeal_ne_bot k p a b c z⟩

/-- The actual residue quotient is k, so the actual coordinate place has degree one. -/
theorem kloostermanAffinePlace_degree (z : KloostermanAffinePoint k p a b c) :
    placeDegree k (KloostermanCover p a b c) (kloostermanAffinePlace k p a b c z)=1 := by
  change Module.finrank k (ringOfIntegers k (KloostermanCover p a b c) ⧸
    kloostermanIntegralPointIdeal k p a b c z)=1
  rw [(kloostermanIntegralPointQuotient k p a b c z).toLinearEquiv.finrank_eq,
    Module.finrank_self]

/-- Distinct actual unit affine solutions determine distinct actual coordinate places. -/
theorem kloostermanAffinePlace_injective : Function.Injective (kloostermanAffinePlace k p a b c) := by
  intro z w h
  apply kloostermanIntegralPointIdeal_injective k p a b c
  exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (Sum.inl.inj h)

/-- Genuine unit affine solutions inject into the actual degree-one coordinate places. -/
def kloostermanAffineRationalPlaceEmbedding :
    KloostermanAffinePoint k p a b c ↪
      {P : PlaceA k (KloostermanCover p a b c) | placeDegree k (KloostermanCover p a b c) P=1} where
  toFun z := ⟨kloostermanAffinePlace k p a b c z,kloostermanAffinePlace_degree k p a b c z⟩
  inj' := fun _ _ h => kloostermanAffinePlace_injective k p a b c (congrArg Subtype.val h)

/-- The actual affine count is bounded by the actual rational-place count whenever it is finite. -/
theorem kloostermanAffine_card_le_rational_places
    (hfin : {P : PlaceA k (KloostermanCover p a b c) |
      placeDegree k (KloostermanCover p a b c) P=1}.Finite) :
    Nat.card (KloostermanAffinePoint k p a b c) ≤
      {P : PlaceA k (KloostermanCover p a b c) | placeDegree k (KloostermanCover p a b c) P=1}.ncard := by
  let := hfin.to_subtype
  exact Nat.card_le_card_of_injective (kloostermanAffineRationalPlaceEmbedding k p a b c)
    (kloostermanAffineRationalPlaceEmbedding k p a b c).injective

end
end ChowlaAndTwinPrimeOverFqT
