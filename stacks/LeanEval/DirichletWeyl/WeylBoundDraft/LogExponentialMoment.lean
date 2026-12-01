module
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialFourierMoment

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LogExponentialMoment
open MeasureTheory

/-- A true small-height power above one and a bounded large-height profile give the required envelope. -/
theorem global_bound {F : ℝ→ℂ} {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hsmall : ∀r : ℝ,‖F r‖≤A*Real.exp ((5/4)*r)) (hlarge : ∀r : ℝ,‖F r‖≤B) :
    ∀r : ℝ,‖F r‖≤(A+B)*Real.exp r := by
  intro r
  by_cases hr : 0≤r
  · exact (hlarge r).trans (by
      have he := Real.one_le_exp_iff.mpr hr
      nlinarith [mul_nonneg hA (Real.exp_pos r).le])
  · exact (hsmall r).trans (by
      have he := Real.exp_le_exp.mpr (show (5/4)*r≤r by linarith)
      nlinarith [mul_le_mul_of_nonneg_left he hA,mul_nonneg hB (Real.exp_pos r).le])

/-- The exponential logarithmic moment is genuinely integrable, not a consequence of Schwartz decay alone. -/
theorem integrable_moment {F : ℝ→ℂ} (hF : Continuous F) {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hsmall : ∀r : ℝ,‖F r‖≤A*Real.exp ((5/4)*r)) (hlarge : ∀r : ℝ,‖F r‖≤B) :
    Integrable (fun r : ℝ => Real.exp (-r)*‖F r‖) := by
  apply ((ExponentialFourierMoment.integrable_exp_abs (by norm_num : (0:ℝ)<1/4)).const_mul (A+B)).mono'
    (by fun_prop)
  filter_upwards [] with r
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases hr : 0≤r
  · rw [abs_of_nonneg hr]
    calc
      _ ≤ B*Real.exp (-r) := by nlinarith [mul_le_mul_of_nonneg_left (hlarge r) (Real.exp_pos (-r)).le]
      _ ≤ (A+B)*Real.exp (-(1/4)*r) := by
        have he := Real.exp_le_exp.mpr (show -r≤-(1/4)*r by linarith)
        nlinarith [mul_le_mul_of_nonneg_left he hB,mul_nonneg hA (Real.exp_pos (-(1/4)*r)).le]
  · rw [abs_of_neg (lt_of_not_ge hr)]
    calc
      _ ≤ Real.exp (-r)*(A*Real.exp ((5/4)*r)) := mul_le_mul_of_nonneg_left (hsmall r) (Real.exp_pos _).le
      _ = A*Real.exp (-(1/4)*(-r)) := by rw [mul_left_comm,←Real.exp_add];congr 2;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (Real.exp_pos _).le

end DirichletWeylBound.LogExponentialMoment
