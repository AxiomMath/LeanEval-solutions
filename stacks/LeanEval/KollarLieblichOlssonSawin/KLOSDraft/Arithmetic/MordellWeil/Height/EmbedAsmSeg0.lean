module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsm1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedCubeRelations
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.Projective

set_option maxSynthPendingDepth 3

/-!
# Segre half (node `HT-3`): invertibility of the external product

All statements here concern `N0 := extProd A ℒ = p₁^*ℒ ⊗ p₂^*ℒ` on `A × A`.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  Stacks.Ample
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace KLOS.MordellWeil.Height.Asm

universe u

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- **EXTERNAL (L0).** The external product `p₁^*ℒ ⊗ p₂^*ℒ` of an invertible module is invertible
(`Stacks.SheafOfModules.isInvertible_schemeTensor`, `isInvertible_pullbackOver`; convert between the
Stacks and `AlgebraicGeometry` spellings of invertibility). -/
theorem isInvertibleModule_extProd (ℒ : A.left.Modules) [IsInvertibleModule A.left ℒ] :
    IsInvertibleModule (A ⊗ A).left (extProd A ℒ) := by
  have hL := KLOS.MordellWeil.Height.stacksInvertible A ℒ
  have hP1 := Stacks.Groupoids.isInvertible_pullbackOver (fst A A) ℒ hL
  have hP2 := Stacks.Groupoids.isInvertible_pullbackOver (snd A A) ℒ hL
  have hE := Stacks.SheafOfModules.isInvertible_schemeTensor (A ⊗ A).left _ _ hP1 hP2
  exact Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hE

end KLOS.MordellWeil.Height.Asm

end
