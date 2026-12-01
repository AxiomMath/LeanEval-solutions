module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Core
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Act

/-!
# `Sp_4`: the Levi `SL_2` as a product `Y X Y X` of root groups, and torus action
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.C

open Matrix CFSG.Open NikolovSegal.Quasisimple.Width.Sp
open scoped MatrixGroups

variable {K : Type} [Field K]

/-- `x(t) = [[1,t],[0,1]]` -/
@[expose] def xSL (t : K) : SL(2, K) := ⟨!![1, t; 0, 1], by simp [det_fin_two]⟩

/-- `y(t) = [[1,0],[t,1]]` -/
@[expose] def ySL (t : K) : SL(2, K) := ⟨!![1, 0; t, 1], by simp [det_fin_two]⟩

theorem xSL_val (t : K) : (xSL t : Matrix (Fin 2) (Fin 2) K) = !![1, t; 0, 1] := rfl
theorem ySL_val (t : K) : (ySL t : Matrix (Fin 2) (Fin 2) K) = !![1, 0; t, 1] := rfl

theorem xSL_add (a b : K) : xSL (a + b) = xSL a * xSL b := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, xSL_val, xSL_val, xSL_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem ySL_add (a b : K) : ySL (a + b) = ySL a * ySL b := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, ySL_val, ySL_val, ySL_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem xSL_zero : xSL (0 : K) = 1 := by
  apply Subtype.ext
  rw [xSL_val, Matrix.SpecialLinearGroup.coe_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem ySL_zero : ySL (0 : K) = 1 := by
  apply Subtype.ext
  rw [ySL_val, Matrix.SpecialLinearGroup.coe_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem sl2_dec (g : SL(2, K)) :
    ∃ a b c d : K, g = ySL a * xSL b * ySL c * xSL d := by
  obtain ⟨M, hM⟩ := g
  have hM' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [det_fin_two] using hM
  by_cases hr : M 1 0 = 0
  · have hp : M 0 0 ≠ 0 := fun h => by simp [h, hr] at hM'
    have hM'' : M 0 0 * M 1 1 = 1 := by simpa [hr] using hM'
    refine ⟨-1, (M 0 0 - 1) / M 0 0, M 0 0, (M 0 1 + M 1 1 - 1) / M 0 0, Subtype.ext ?_⟩
    simp only [Matrix.SpecialLinearGroup.coe_mul, xSL_val, ySL_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hr] <;> field_simp
    all_goals first | ring1 | linear_combination (-1 : K) * hM'' | linear_combination hM''
  · refine ⟨0, (M 0 0 - 1) / M 1 0, M 1 0, (M 1 1 - 1) / M 1 0, Subtype.ext ?_⟩
    simp only [Matrix.SpecialLinearGroup.coe_mul, xSL_val, ySL_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    all_goals first | ring1 | linear_combination (-1 : K) * hM' | linear_combination hM'

end NikolovSegal.Quasisimple.LargeField.C
