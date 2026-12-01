module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
open Complex Real
open scoped ContDiff
namespace DirichletWeylBound.CoshResidualPhase

/-- The exact residual cubic phase after cancelling the stationary phase at v=0. -/
@[expose] def shape (v : ℝ) : ℝ := 1 - (Real.cosh v)⁻¹ ^ 2

@[expose] def factor (x v : ℝ) : ℂ := Complex.exp (I * ((2*Real.pi*x*shape v : ℝ) : ℂ))

lemma shape_eq_tanh_sq (v : ℝ) : shape v = Real.tanh v ^ 2 := by
  rw [shape,Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos v).ne'
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq v]

lemma shape_nonneg (v : ℝ) : 0 ≤ shape v := by
  rw [shape_eq_tanh_sq]
  positivity

lemma shape_lt_one (v : ℝ) : shape v < 1 := by
  rw [shape_eq_tanh_sq]
  exact Real.tanh_sq_lt_one v

lemma shape_pos {v : ℝ} (hv : v ≠ 0) : 0 < shape v := by
  rw [shape_eq_tanh_sq,Real.tanh_eq_sinh_div_cosh]
  exact sq_pos_of_ne_zero (div_ne_zero (Real.sinh_ne_zero.mpr hv) (Real.cosh_pos v).ne')

lemma shape_even (v : ℝ) : shape (-v) = shape v := by simp [shape]

lemma shape_zero : shape 0 = 0 := by simp [shape]

lemma norm_factor (x v : ℝ) : ‖factor x v‖ = 1 := by
  rw [factor,Complex.norm_exp]
  simp

lemma contDiff_shape : ContDiff ℝ ∞ shape := by
  unfold shape
  exact contDiff_const.sub ((Real.contDiff_cosh.inv (fun v => (Real.cosh_pos v).ne')).pow 2)

lemma hasDerivAt_shape (v : ℝ) :
    HasDerivAt shape (2*Real.sinh v/(Real.cosh v)^3) v := by
  have h := (hasDerivAt_const v (1:ℝ)).sub (((Real.hasDerivAt_cosh v).inv (Real.cosh_pos v).ne').pow 2)
  convert h using 1 <;> try rfl
  simp only [Pi.inv_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp [(Real.cosh_pos v).ne']
  ring

/-- The logarithmic phase derivative used in the genuine extra Mellin direction. -/
lemma hasDerivAt_log_shape {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (fun w => Real.log (shape w)) (2/(Real.sinh v*Real.cosh v)) v := by
  have h := (hasDerivAt_shape v).log (shape_pos hv).ne'
  convert h using 1
  rw [shape_eq_tanh_sq,Real.tanh_eq_sinh_div_cosh]
  have hs := Real.sinh_ne_zero.mpr hv
  have hc := (Real.cosh_pos v).ne'
  field_simp

/-- Exact curvature, without a Taylor approximation near zero. -/
lemma hasDerivAt_log_shape_slope {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (fun w => 2/(Real.sinh w*Real.cosh w))
      (-2*((Real.cosh v)^2+(Real.sinh v)^2)/(Real.sinh v*Real.cosh v)^2) v := by
  have hs := Real.sinh_ne_zero.mpr hv
  have hc := (Real.cosh_pos v).ne'
  have h := (hasDerivAt_const v (2:ℝ)).div ((Real.hasDerivAt_sinh v).mul (Real.hasDerivAt_cosh v)) (mul_ne_zero hs hc)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  · simp only [Pi.mul_apply]; ring
  · simp

end DirichletWeylBound.CoshResidualPhase
