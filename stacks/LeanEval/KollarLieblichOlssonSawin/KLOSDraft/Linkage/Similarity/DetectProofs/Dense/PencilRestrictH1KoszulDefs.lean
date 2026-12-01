module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Restrict
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleEquivalence

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Twisting by a tensor power of an invertible sheaf (definitions for the Koszul filtration)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace KLOS.Lsim.Dense

/-- `M ⊗ A^m` (the spelling used in the statement of `ci_h1_vanishing`). -/
abbrev twT (X : Scheme.{u}) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (M : X.Modules) (m : ℕ) :
    X.Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj M).obj (tpow X A m)

/-- The functor `M ↦ M ⊗ A^m`. -/
abbrev twF (X : Scheme.{u}) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (m : ℕ) :
    X.Modules ⥤ X.Modules :=
  (Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj (tpow X A m)

theorem twF_obj (X : Scheme.{u}) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (m : ℕ) (M : X.Modules) :
    (twF X A m).obj M = twT X A M m := rfl

theorem twF_exact (X : Scheme.{u}) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (m : ℕ) :
    exactFunctor X.Modules X.Modules (twF X A m) := by
  haveI : Stacks.Ample.IsInvertibleModule X (tpow X A m) :=
    Stacks.SheafOfModules.TensorPower.isInvertible_tensorPower _ _ _ _
  exact Stacks.SheafOfModules.isFlat_of_isInvertible_ringedSite
    (⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩ : TopCat.Sheaf CommRingCat X) _
    (tpow X A m) inferInstance

end KLOS.Lsim.Dense

end
