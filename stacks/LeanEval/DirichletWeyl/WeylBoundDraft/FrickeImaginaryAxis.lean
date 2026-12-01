module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeMatrix
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.FrickeImaginaryAxis
open Complex UpperHalfPlane
variable {q : ℕ} [NeZero q]

lemma level_pos : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)

/-- The literal Fricke action on the genuine positive imaginary axis. -/
lemma action {y : ℝ} (hy : 0<y) :
    FrickeMatrix.W q • ofComplex (Complex.I*y)=ofComplex (Complex.I*((1/((q:ℝ)*y):ℝ):ℂ)) := by
  apply UpperHalfPlane.ext
  rw [FrickeMatrix.coe_smul,ofComplex_apply_of_im_pos (by simpa using hy),
    ofComplex_apply_of_im_pos (by simpa using one_div_pos.mpr (mul_pos level_pos hy))]
  change -1/((q:ℂ)*(Complex.I*(y:ℂ)))=Complex.I*((1/((q:ℝ)*y):ℝ):ℂ)
  push_cast
  field_simp
  simp [Complex.I_sq]
  field_simp

lemma scale_pos : 0<Real.sqrt (q:ℝ) := Real.sqrt_pos.mpr level_pos

lemma scale_sq : (Real.sqrt (q:ℝ))^2=q := Real.sq_sqrt level_pos.le

/-- Exact square-root level scaling, with no root-number or eigenform hypothesis. -/
lemma scaled_action {y : ℝ} (hy : 0<y) :
    FrickeMatrix.W q • ofComplex (Complex.I*((y/Real.sqrt (q:ℝ):ℝ):ℂ))=
      ofComplex (Complex.I*((1/(Real.sqrt (q:ℝ)*y):ℝ):ℂ)) := by
  rw [action (div_pos hy scale_pos)]
  apply congrArg ofComplex
  apply congrArg (fun r : ℝ => Complex.I*(r:ℂ))
  congr 1
  calc
    (q:ℝ)*(y/Real.sqrt (q:ℝ))=(Real.sqrt (q:ℝ)*Real.sqrt (q:ℝ))*(y/Real.sqrt (q:ℝ)) := by
      congr 1
      simpa only [pow_two] using (scale_sq (q := q)).symm
    _=Real.sqrt (q:ℝ)*y := by field_simp

end DirichletWeylBound.FrickeImaginaryAxis
