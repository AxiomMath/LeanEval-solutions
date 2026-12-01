module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicBaseReg
public import StacksFrontier.AlgebraicGeometry.Properties.Regular
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

set_option maxSynthPendingDepth 3

/-! Helper lemmas for `PicBase`: irreducibility of connected schemes smooth over `𝔸¹_K`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Lsim

theorem smooth_over_line_irreducible {K : Type u} [Field K] {W : Scheme.{u}}
    (f : W ⟶ 𝔸(PUnit.{u+1}; Spec (.of K))) [Smooth f] [ConnectedSpace W] :
    IrreducibleSpace W := by
  haveI : Smooth (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)) := AffineSpace.smooth_over _ _
  haveI : Smooth (f ≫ (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K))) := inferInstance
  have hreg := smooth_over_line_isRegular f
  haveI : IsLocallyNoetherian W := by
    haveI : IsLocallyNoetherian (Spec (CommRingCat.of K)) := inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian (f ≫ (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)))
  haveI : IsNormal W := isNormal_of_isRegular W hreg
  haveI : IsIntegral W := Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal
  infer_instance

end KLOS.Lsim

end
