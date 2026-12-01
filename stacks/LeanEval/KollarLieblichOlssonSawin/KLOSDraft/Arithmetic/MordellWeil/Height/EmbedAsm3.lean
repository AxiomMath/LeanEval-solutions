module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsm1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedCubeRelations

set_option maxSynthPendingDepth 3

/-!
# Group-law translations for the rational points (node `HT-3`)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  Stacks.Ample
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace KLOS.MordellWeil.Height.Asm

universe u

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- The rational point of `A` (as a morphism out of the unit) attached to `x : A(k)`. -/
abbrev ptOf (x : Additive (𝟙_ (Over (Spec (.of k))) ⟶ A)) : 𝟙_ (Over (Spec (.of k))) ⟶ A :=
  Additive.toMul x

theorem ptOf_two_nsmul (x : Additive (𝟙_ (Over (Spec (.of k))) ⟶ A)) :
    ptOf A (2 • x) = ptOf A x ≫ (𝟙 A : A ⟶ A) ^ (2 : ℤ) := by
  rw [GrpObj.comp_zpow, Category.comp_id]
  simp [ptOf, toMul_nsmul]

theorem lift_ptOf_add_sub (x y : Additive (𝟙_ (Over (Spec (.of k))) ⟶ A)) :
    lift (ptOf A (x + y)) (ptOf A (x - y)) = lift (ptOf A x) (ptOf A y) ≫ sumDiff A := by
  unfold sumDiff
  rw [comp_lift]
  congr 1
  · rw [MonObj.comp_mul, lift_fst, lift_snd]
    simp [ptOf, toMul_add]
  · rw [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd]
    simp [ptOf, toMul_sub, div_eq_mul_inv]

end KLOS.MordellWeil.Height.Asm

end
