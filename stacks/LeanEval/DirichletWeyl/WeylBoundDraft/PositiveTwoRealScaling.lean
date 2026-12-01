module
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.PositiveTwoRealScaling
open MeasureTheory Complex Set

/-- Exact simultaneous scaling of a positive-height/whole-line iterated total integral. -/
theorem integral_scale (F : ℝ→ℝ→ℂ) {n : ℝ} (hn : 0<n) :
    (∫y in Ioi (0:ℝ),∫v : ℝ,F (n*y) (n*v)) =
      ((n:ℂ)⁻¹)^2*(∫y in Ioi (0:ℝ),∫v : ℝ,F y v) := by
  simp_rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hn),Complex.real_smul]
  rw [integral_const_mul]
  have h := integral_comp_mul_left_Ioi (fun y => ∫v : ℝ,F y v) 0 hn
  simp only [mul_zero] at h
  rw [h,Complex.real_smul]
  push_cast
  ring

/-- The quadratic Jacobian prefactor cancels exactly. -/
theorem integral_scale_normalized (F : ℝ→ℝ→ℂ) {n : ℝ} (hn : 0<n) (A : ℂ) :
    (∫y in Ioi (0:ℝ),∫v : ℝ,(n:ℂ)^2*A*F (n*y) (n*v)) =
      A*(∫y in Ioi (0:ℝ),∫v : ℝ,F y v) := by
  simp_rw [integral_const_mul]
  rw [integral_scale F hn]
  have hn0 : (n:ℂ)≠0 := ofReal_ne_zero.mpr hn.ne'
  field_simp

end DirichletWeylBound.PositiveTwoRealScaling
