module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.LeafA
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.RegularSchemes

set_option maxSynthPendingDepth 3

/-! Helper lemmas for `PicBase`: reducedness and regularity of schemes smooth over `𝔸¹_K`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Lsim

theorem smooth_over_line_isReduced {K : Type u} [Field K] {W : Scheme.{u}}
    (f : W ⟶ 𝔸(PUnit.{u+1}; Spec (.of K))) [Smooth f] : IsReduced W := by
  haveI : Smooth (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)) := AffineSpace.smooth_over _ _
  haveI : Smooth (f ≫ (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K))) := inferInstance
  exact isReduced_of_smooth_of_isReduced (f ≫ (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)))

theorem smooth_over_line_isRegular {K : Type u} [Field K] {W : Scheme.{u}}
    (f : W ⟶ 𝔸(PUnit.{u+1}; Spec (.of K))) [Smooth f] : IsRegular W := by
  haveI : Smooth (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)) := AffineSpace.smooth_over _ _
  haveI : Smooth (f ≫ (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K))) := inferInstance
  exact isRegular_of_smooth_over_regular (R := K) (f ≫ (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)))

end KLOS.Lsim

end
