module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ComplexGaussianMellin

open Complex MeasureTheory Set

lemma norm_kernel (z : ℂ) (b : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖(y : ℂ)^(z-1) * Complex.exp (-(b : ℂ)*(y : ℂ)^2)‖ =
      y^(z.re-1) * Real.exp (-b*y^2) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_exp]
  simp only [sub_re, one_re, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.ofReal_re]

lemma integrable {z : ℂ} (hz : 0 < z.re) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => (y : ℂ)^(z-1) * Complex.exp (-(b : ℂ)*(y : ℂ)^2))
      (Ioi 0) := by
  have hm : Measurable (fun y : ℝ => (y : ℂ)^(z-1) * Complex.exp (-(b : ℂ)*(y : ℂ)^2)) := by
    fun_prop
  refine (integrableOn_rpow_mul_exp_neg_mul_sq hb (by linarith : -1 < z.re-1)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (norm_kernel z b hy).le

lemma integral {z : ℂ} (hz : 0 < z.re) {b : ℝ} (hb : 0 < b) :
    (∫ y : ℝ in Ioi 0, (y : ℂ)^(z-1) * Complex.exp (-(b : ℂ)*(y : ℂ)^2)) =
      (1/2 : ℂ) * (1/(b : ℂ))^(z/2) * Complex.Gamma (z/2) := by
  have hz2 : 0 < (z/2).re := by simpa using (half_pos hz)
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi hz2 hb
  rw [← integral_comp_rpow_Ioi_of_pos (p := 2) (by norm_num)] at h
  have he : (∫ y : ℝ in Ioi 0, (2 * y^(2-1 : ℝ)) •
      (((y^(2 : ℝ) : ℝ) : ℂ)^(z/2-1) * Complex.exp (-((b : ℂ)*(y^(2 : ℝ) : ℝ))))) =
      2 * ∫ y : ℝ in Ioi 0, (y : ℂ)^(z-1) * Complex.exp (-(b : ℂ)*(y : ℂ)^2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hp : ((y : ℂ)^2)^(z/2-1) = (y : ℂ)^(z-2) := by
      rw [← Complex.cpow_nat_mul' (n := 2)]
      · congr 1; ring
      · simp [Complex.arg_ofReal_of_nonneg hy.le, Real.pi_pos]
      · simp [Complex.arg_ofReal_of_nonneg hy.le, Real.pi_pos.le]
    norm_num only [show (2 : ℝ)-1=1 by norm_num, Real.rpow_one, Real.rpow_two,
      Complex.ofReal_pow, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hp]
    have hyP : (y : ℂ) * (y : ℂ)^(z-2) = (y : ℂ)^(z-1) := by
      nth_rw 1 [← Complex.cpow_one (y : ℂ)]
      rw [← Complex.cpow_add _ _ hyC]
      congr 1; ring
    simpa only [← neg_mul, mul_assoc] using congrArg
      (fun w : ℂ => 2*w*Complex.exp (-(b : ℂ)*(y : ℂ)^2)) hyP
  rw [he] at h
  linear_combination (1/2 : ℂ) * h

end DirichletWeylBound.ComplexGaussianMellin
