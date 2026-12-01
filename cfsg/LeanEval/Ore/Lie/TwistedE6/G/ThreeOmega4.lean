module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeOmega3
public import LeanEval.Ore.Lie.TwistedE6.G.Sl3Cov9K
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Psi

/-!
# ²E₆(3), node 1: `alphaSL` as a homomorphism and its values on the four simple transvections
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open Matrix
open scoped MatrixGroups

variable {k : Type} [Field k] (θ : k →+* k)

theorem Wsl_mul_self : (Wsl : SL(3, k)) * Wsl = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Wsl, Matrix.mul_apply, Fin.sum_univ_three]

theorem trSL_mul (g h : SL(3, k)) : trSL (g * h) = trSL h * trSL g := by
  apply Subtype.ext
  simp [trSL_val, Matrix.transpose_mul]

/-- `alphaSL` as a homomorphism -/
@[expose] def alphaHom : SL(3, k) →* SL(3, k) where
  toFun := alphaSL θ
  map_one' := by
    unfold alphaSL
    rw [map_one, inv_one]
    have : trSL (1 : SL(3, k)) = 1 := Subtype.ext (by simp [trSL_val])
    rw [this, mul_one, Wsl_mul_self]
  map_mul' g h := by
    unfold alphaSL
    rw [map_mul, _root_.mul_inv_rev, trSL_mul]
    calc Wsl * (trSL ((Matrix.SpecialLinearGroup.map θ g)⁻¹) * trSL ((Matrix.SpecialLinearGroup.map θ h)⁻¹)) * Wsl
        = Wsl * trSL ((Matrix.SpecialLinearGroup.map θ g)⁻¹) * (Wsl * Wsl) *
            trSL ((Matrix.SpecialLinearGroup.map θ h)⁻¹) * Wsl := by
          rw [Wsl_mul_self]; group
      _ = _ := by group

theorem alphaHom_apply (g : SL(3, k)) : alphaHom θ g = alphaSL θ g := rfl

theorem map_tv (i j : Fin 3) (h : i ≠ j) (c : k) :
    Matrix.SpecialLinearGroup.map θ (tv i j h c) = tv i j h (θ c) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.map_apply_coe, coe_tv, coe_tv, map_add, map_one]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp

theorem alphaSL_tv (i j : Fin 3) (h : i ≠ j) (c : k) :
    alphaSL θ (tv i j h c) = Wsl * trSL (tv i j h (-θ c)) * Wsl := by
  unfold alphaSL
  rw [map_tv, tv_inv]

theorem alphaSL_tv01 (c : k) : alphaSL θ (tv 0 1 (by decide) c) = tv 1 2 (by decide) (θ c) := by
  rw [alphaSL_tv]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, trSL_val]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Wsl, Matrix.mul_apply, Fin.sum_univ_three, coe_tv, Matrix.single_apply, Matrix.vecMul, dotProduct,
      Matrix.one_apply, Matrix.add_apply]

theorem alphaSL_tv12 (c : k) : alphaSL θ (tv 1 2 (by decide) c) = tv 0 1 (by decide) (θ c) := by
  rw [alphaSL_tv]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, trSL_val]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Wsl, Matrix.mul_apply, Fin.sum_univ_three, coe_tv, Matrix.single_apply, Matrix.vecMul, dotProduct,
      Matrix.one_apply, Matrix.add_apply]

theorem alphaSL_tv10 (c : k) : alphaSL θ (tv 1 0 (by decide) c) = tv 2 1 (by decide) (θ c) := by
  rw [alphaSL_tv]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, trSL_val]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Wsl, Matrix.mul_apply, Fin.sum_univ_three, coe_tv, Matrix.single_apply, Matrix.vecMul, dotProduct,
      Matrix.one_apply, Matrix.add_apply]

theorem alphaSL_tv21 (c : k) : alphaSL θ (tv 2 1 (by decide) c) = tv 1 0 (by decide) (θ c) := by
  rw [alphaSL_tv]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, trSL_val]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Wsl, Matrix.mul_apply, Fin.sum_univ_three, coe_tv, Matrix.single_apply, Matrix.vecMul, dotProduct,
      Matrix.one_apply, Matrix.add_apply]

end CFSG.LeanEval.Ore.TwistedE6Core
