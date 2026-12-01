module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Invertible
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.SerreDualityLocallyFree

set_option maxSynthPendingDepth 3

/-!
# `(M ⊗ P^∨) ⊗ P ≅ M` for an invertible `P` (leaf (d))
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.HI.D

variable {Y : Scheme.{u}}

instance isIso_dualContraction (M P : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 P] :
    IsIso (Stacks.Duality.dualContraction M P) := by
  have hP : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 P :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance
  have hε : IsIso (Stacks.SheafOfModules.evaluation Y.presheaf Y.ringCatSheaf.property P) :=
    Stacks.SheafOfModules.Invertible.isIso_evaluation _ _ _
  unfold Stacks.Duality.dualContraction
  letI := SheafOfModules.monoidalCategorySheafTensor Y.sheaf
  haveI : IsIso (C := Stacks.SheafOfModules.DerivedMonoidal.Mod Y.sheaf)
      (Stacks.SheafOfModules.evaluation Y.presheaf Y.ringCatSheaf.property P) := hε
  exact IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso'
    (@MonoidalCategory.whiskerLeft_isIso _ _ (SheafOfModules.monoidalCategorySheafTensor Y.sheaf)
      M _ _ _ this) (Iso.isIso_hom _))

end KLOS.HI.D

end
