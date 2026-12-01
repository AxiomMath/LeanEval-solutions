module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsm1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmSeg0
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmSeg1x
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedCubeRelations
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.Projective

set_option maxSynthPendingDepth 3

/-!
# Segre half (node `HT-3`): ampleness of the external product

All statements here concern `N0 := extProd A ℒ = p₁^*ℒ ⊗ p₂^*ℒ` on `A × A`.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  Stacks.Ample
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace KLOS.MordellWeil.Height.Asm

universe u

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- **EXTERNAL (L1).** The external product of an ample invertible module with itself is ample on
`A × A` (Stacks: ample on a product, e.g. via `Segre`/very ample; or: `p₁^*ℒ ⊗ p₂^*ℒ` is ample
because it is relatively ample for both projections). -/
theorem isAmple_extProd [IsAbelianVariety k A] (ℒ : A.left.Modules) [IsInvertibleModule A.left ℒ]
    (hℒ : IsAmple A.left ℒ) :
    haveI := isInvertibleModule_extProd A ℒ
    IsAmple (A ⊗ A).left (extProd A ℒ) := by
  have : QuasiSeparatedSpace (Spec (CommRingCat.of k)) := inferInstance
  exact Stacks.AmpleExternalTensor.isAmple_externalTensor A.hom A.hom ℒ ℒ hℒ hℒ

end KLOS.MordellWeil.Height.Asm

end
