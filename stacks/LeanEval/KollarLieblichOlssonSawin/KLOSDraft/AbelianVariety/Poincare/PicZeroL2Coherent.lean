module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroSlices
public import StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.ChowStalk

set_option maxSynthPendingDepth 3

/-!
# L2, node (1): coherence of `Rⁿ p₂_* Q`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

attribute [local instance 10000] HasDerivedCategory.standard

theorem isProper_snd_left {X Y : Ob L} [IsProper X.hom] : IsProper (snd X Y).left := by
  change IsProper (pullback.snd X.hom Y.hom)
  infer_instance

theorem isLocallyNoetherian_left_of_proper {Y : Ob L} [IsProper Y.hom] : IsLocallyNoetherian Y.left :=
  LocallyOfFiniteType.isLocallyNoetherian Y.hom

theorem isCoherent_lineBundle {Z : Ob L} [IsProper Z.hom] (Q : LineBundle Z) :
    (Q.M : Z.left.Modules).IsCoherent := by
  haveI := isLocallyNoetherian_left_of_proper (Y := Z)
  haveI := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ Q.M Q.inv
  exact Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible Z.left Q.M

theorem higherDirectImage_isCoherent' {X Y : Ob L} [IsProper X.hom] [IsProper Y.hom]
    (Q : LineBundle (X ⊗ Y)) (n : ℕ) : (((Scheme.Modules.pushforward (snd X Y).left).rightDerivedPlus n).obj Q.M).IsCoherent := by
  haveI := isProper_snd_left (X := X) (Y := Y)
  haveI := isLocallyNoetherian_left_of_proper (Y := Y)
  haveI : IsProper (X ⊗ Y).hom := by
    rw [← Over.w (snd X Y)]; infer_instance
  have h := isCoherent_lineBundle Q
  exact AlgebraicGeometry.ProperCoherenceWitness.higherDirectImageIsCoherent _ _ (snd X Y).left
    inferInstance inferInstance (Q.M : (X ⊗ Y).left.Modules) h n

end KLOS.AV
end
