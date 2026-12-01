module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmSeg0
public import StacksFrontier.AlgebraicGeometry.Properties.AmpleExternalTensorProduct

set_option maxSynthPendingDepth 3

/-!
# The external product as an external tensor product

Identifies the module `extProd A ℒ` on `A ×_k A` with the external tensor product of Stacks
(`Stacks.AmpleExternalTensor.externalTensor`), so that ampleness results from Stacks apply.
Part of the segre/cube assembly in the height embedding (`EmbedAsmSeg*`).

## Main results
* `KLOS.MordellWeil.Height.Asm.extProd_eq_externalTensor` : `extProd A ℒ` is, by definition,
  the external tensor product of `ℒ` with itself over `A ×_k A`.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  Stacks.Ample Limits

namespace KLOS.MordellWeil.Height.Asm

universe u

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- `extProd` is the external tensor product of Stacks over the fibre product `A ×_k A`. -/
theorem extProd_eq_externalTensor (ℒ : A.left.Modules) :
    extProd A ℒ = Stacks.AmpleExternalTensor.externalTensor A.hom A.hom ℒ ℒ := rfl

end KLOS.MordellWeil.Height.Asm
end
