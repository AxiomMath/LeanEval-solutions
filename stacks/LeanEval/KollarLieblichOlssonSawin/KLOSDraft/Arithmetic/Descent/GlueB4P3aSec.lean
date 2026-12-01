module

public import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Stalk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3aAlg

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, leaf P3a: calculus of pulled-back sections
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace KLOS.Descent.Glue

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules)

/-- restricting the pulled-back section to a smaller open. -/
theorem pbSec_res {U : X.Opens} {V V' : Y.Opens} (hV : V ≤ f ⁻¹ᵁ U) (h : V' ≤ V) (a : Γ(F, U)) :
    ((Scheme.Modules.pullback f).obj F).presheaf.map (homOfLE h).op (pbSec f F V hV a) =
      pbSec f F V' (h.trans hV) a := by
  unfold pbSec Scheme.Modules.pullbackSection
  exact (PresheafOfModules.map_comp_apply _ _ _ _).symm

/-- naturality of the pulled-back section in the open of the target. -/
theorem pbSec_res_source {U U' : X.Opens} (hU : U' ≤ U) {V : Y.Opens} (hV : V ≤ f ⁻¹ᵁ U')
    (a : Γ(F, U)) :
    pbSec f F V hV (F.presheaf.map (homOfLE hU).op a) =
      pbSec f F V (hV.trans (Scheme.Hom.preimage_mono f hU)) a := by
  have h := Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections_naturality f F hU a
  unfold pbSec Scheme.Modules.pullbackSection
  change ((Scheme.Modules.pullback f).obj F).val.map (homOfLE hV).op
    (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections f F U' (F.presheaf.map
      (homOfLE hU).op a)) = _
  rw [h]
  exact (PresheafOfModules.map_comp_apply _ _ _ _).symm

/-- semilinearity of the pulled-back section. -/
theorem pbSec_smul {U : X.Opens} {V : Y.Opens} (hV : V ≤ f ⁻¹ᵁ U) (r : Γ(X, U)) (a : Γ(F, U)) :
    pbSec f F V hV (r • a) = (f.appLE U V hV).hom r • pbSec f F V hV a := by
  letI := Scheme.Modules.pullbackSectionsModule f F U V hV
  exact (Scheme.Modules.pullbackSectionₗ f F U V hV).map_smul r a

/-- restriction of sections of a module is semilinear. -/
theorem modules_map_smul (M : Y.Modules) {A B : Y.Opens} (h : B ≤ A) (r : Γ(Y, A))
    (x : Γ(M, A)) :
    M.presheaf.map (homOfLE h).op (r • x) =
      Y.presheaf.map (homOfLE h).op r • M.presheaf.map (homOfLE h).op x :=
  Scheme.Modules.map_smul M (homOfLE h) r x

end KLOS.Descent.Glue

end
