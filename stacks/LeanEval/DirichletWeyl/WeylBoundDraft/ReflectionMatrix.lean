module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ReflectionMatrix
open scoped MatrixGroups
open UpperHalfPlane Matrix

/-- Integral conjugation by the actual reflection matrix diag(-1,1). -/
def sl (g : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
    rw [Matrix.det_fin_two]
    change g 0 0 * g 1 1 - (-g 0 1) * (-g 1 0)=1
    rw [neg_mul_neg]
    exact (Matrix.det_fin_two g.val).symm.trans g.property⟩

@[simp] lemma sl_apply (g : SL(2, ℤ)) :
    (sl g : Matrix (Fin 2) (Fin 2) ℤ) = !![g 0 0, -g 0 1; -g 1 0, g 1 1] := rfl

@[simp] lemma sl_involutive (g : SL(2, ℤ)) : sl (sl g) = g := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl]

lemma J_mul_J : J*J=1 := by simpa only [pow_two] using J_sq

lemma inv_J : J⁻¹=J := inv_eq_of_mul_eq_one_right J_mul_J

/-- Actual GL conjugation, so the negative determinant action is handled by Mathlib's J. -/
lemma coe_sl (g : SL(2, ℤ)) : (sl g : GL (Fin 2) ℝ)=J*(g : GL (Fin 2) ℝ)*J := by
  apply Units.ext
  change (sl g : Matrix (Fin 2) (Fin 2) ℤ).map (fun x => (x:ℝ)) =
    !![-1,0;0,1] * (g : Matrix (Fin 2) (Fin 2) ℤ).map (fun x => (x:ℝ)) * !![-1,0;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sl, Matrix.mul_apply, Matrix.vecMul, Fin.sum_univ_two]
  all_goals rfl

lemma smul (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    J • (g • z)=sl g • (J • z) := by
  change J • ((g : GL (Fin 2) ℝ) • z)=(sl g : GL (Fin 2) ℝ) • (J • z)
  rw [coe_sl, mul_smul, mul_smul, ← mul_smul J J, J_mul_J, one_smul]

lemma J_involutive (z : UpperHalfPlane) : J • (J • z)=z := by
  rw [← mul_smul, J_mul_J, one_smul]

end DirichletWeylBound.ReflectionMatrix
