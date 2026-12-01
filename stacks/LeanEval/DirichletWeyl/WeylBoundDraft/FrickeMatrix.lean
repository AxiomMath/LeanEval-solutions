module
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FrickeMatrix
open Matrix UpperHalfPlane
variable (q : ℕ) [NeZero q]

/-- The genuine determinant-q Fricke matrix, without normalizing its projective scalar. -/
def W : GL (Fin 2) ℝ := .mkOfDetNeZero !![0,-1;(q:ℝ),0] (by
  simpa [Matrix.det_fin_two_of] using (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q:ℝ)≠0))

lemma W_val : (W q).val=!![0,-1;(q:ℝ),0] := rfl

lemma det_W : (W q).val.det=(q:ℝ) := by simp [W,Matrix.det_fin_two_of]

lemma det_pos : 0 < (W q).val.det := by rw [det_W]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)

lemma coe_smul (z : ℍ) : (↑(W q • z):ℂ) = -1 / ((q:ℂ)*z) := by
  rw [coe_smul_of_det_pos (det_pos q)]
  simp [num,denom,W]

lemma involutive (z : ℍ) : W q • W q • z = z := by
  apply UpperHalfPlane.ext
  rw [coe_smul,coe_smul]
  have hq : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hz : (z:ℂ)≠0 := ne_zero z
  field_simp

end DirichletWeylBound.FrickeMatrix
