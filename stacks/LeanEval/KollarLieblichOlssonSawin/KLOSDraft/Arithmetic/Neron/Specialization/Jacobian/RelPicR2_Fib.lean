module

public import StacksFrontier.AlgebraicGeometry.Morphisms.SmoothFiberDimensionLocallyConstant
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

set_option maxSynthPendingDepth 3

/-!
# Definitions for L5: regular fibrations and generic field points
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec.R2

/-- `p : Y ⟶ S` is a smooth relative curve over a regular integral Noetherian scheme with
integral fibres. -/
structure RegularFibration {Y S : Scheme.{u}} (p : Y ⟶ S) : Prop where
  isIntegral : IsIntegral S
  isLocallyNoetherian : IsLocallyNoetherian S
  compactSpace : CompactSpace S
  regular : IsRegular S
  smooth : SmoothOfRelativeDimension 1 p
  quasiCompact : QuasiCompact p
  quasiSeparated : QuasiSeparated p
  integralFibres : ∀ s : S, IsIntegral (p.fiber s)

/-- `η : Spec K ⟶ S` is the generic point of `S` with its residue field. -/
def IsGenericFieldPoint {S : Scheme.{u}} [IsIntegral S] {K : Type u} [Field K]
    (η : Spec (CommRingCat.of K) ⟶ S) : Prop :=
  ∃ e : Spec (CommRingCat.of K) ≅ Spec (S.residueField (genericPoint S)),
    η = e.hom ≫ S.fromSpecResidueField (genericPoint S)

end KLOS.Neron.Spec.R2

end
