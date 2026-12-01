module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Product

set_option maxSynthPendingDepth 3

/-!
# Base change of a surjective homomorphism of abelian varieties
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.AV.PSP

variable {L K : Type u} [Field L] [Field K] [Algebra L K]

/-- the base change of `X` to `K`. -/
abbrev bc (X : Over (Spec (.of L))) : Over (Spec (.of K)) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap L K)))).obj X

theorem isMonHom_bc {J B : Over (Spec (.of L))} [GrpObj J] [GrpObj B] (f : J ⟶ B) [IsMonHom f] :
    IsMonHom ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap L K)))).map f) :=
  isMonHom_pullback_map _ f

theorem surjective_bc {J B : Over (Spec (.of L))} (f : J ⟶ B) (hs : Function.Surjective f.left) :
    Function.Surjective ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap L K)))).map f).left := by
  have hpb := KLOS.AV.isPullback_pullback_map (Spec.map (CommRingCat.ofHom (algebraMap L K))) f
  haveI : Surjective f.left := ⟨hs⟩
  haveI : Surjective ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap L K)))).map f).left :=
    MorphismProperty.of_isPullback (P := @Surjective) hpb inferInstance
  exact fun y => Surjective.surj y

end KLOS.AV.PSP

end
