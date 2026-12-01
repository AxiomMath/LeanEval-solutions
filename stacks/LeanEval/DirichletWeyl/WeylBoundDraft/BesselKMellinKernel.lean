module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ComplexGaussianMellin
public import Mathlib.MeasureTheory.Integral.Gamma

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselKMellinKernel

open Complex MeasureTheory Set

noncomputable def kernel (ν s : ℂ) (y v : ℝ) : ℂ :=
  (y : ℂ)^(s-ν-1) * Complex.exp (-(v : ℂ)-(y : ℂ)^2/(v : ℂ)) * (v : ℂ)^(ν-1)

lemma kernel_eq (ν s : ℂ) (y v : ℝ) :
    kernel ν s y v =
      (Complex.exp (-(v : ℂ)) * (v : ℂ)^(ν-1)) *
        ((y : ℂ)^((s-ν)-1) * Complex.exp (-((1/v : ℝ) : ℂ)*(y : ℂ)^2)) := by
  rw [kernel, show -(v : ℂ)-(y : ℂ)^2/(v : ℂ) =
    -(v : ℂ)+(-((1/v : ℝ) : ℂ)*(y : ℂ)^2) by push_cast; ring, Complex.exp_add]
  ring

lemma norm_kernel (ν s : ℂ) {y v : ℝ} (hy : 0 < y) (hv : 0 < v) :
    ‖kernel ν s y v‖ =
      (Real.exp (-v) * v^(ν.re-1)) *
        (y^(s.re-ν.re-1) * Real.exp (-(1/v)*y^2)) := by
  rw [kernel_eq, norm_mul, norm_mul, Complex.norm_exp,
    Complex.norm_cpow_eq_rpow_re_of_pos hv, ComplexGaussianMellin.norm_kernel (s-ν) (1/v) hy]
  simp

lemma integrable_y {ν s : ℂ} (h : ν.re < s.re) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun y : ℝ => kernel ν s y v) (Ioi 0) := by
  simpa only [IntegrableOn, kernel_eq] using
    (ComplexGaussianMellin.integrable (z := s-ν) (by simpa using sub_pos.mpr h)
      (one_div_pos.mpr hv)).const_mul (Complex.exp (-(v : ℂ)) * (v : ℂ)^(ν-1))

lemma integral_norm_y {ν s : ℂ} (h : ν.re < s.re) {v : ℝ} (hv : 0 < v) :
    (∫ y : ℝ in Ioi 0, ‖kernel ν s y v‖) =
      (1/2 * Real.Gamma ((s.re-ν.re)/2)) *
        (Real.exp (-v) * v^((s.re+ν.re)/2-1)) := by
  calc
    _ = (Real.exp (-v) * v^(ν.re-1)) *
        ∫ y : ℝ in Ioi 0, y^(s.re-ν.re-1) * Real.exp (-(1/v)*y^2) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun y hy => norm_kernel ν s hy hv
    _ = _ := by
      simp_rw [← Real.rpow_two]
      rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ)<2)
        (by linarith : -1 < s.re-ν.re-1) (one_div_pos.mpr hv)]
      rw [show s.re-ν.re-1+1 = s.re-ν.re by ring, one_div, ← Real.rpow_neg_one,
        ← Real.rpow_mul hv.le]
      rw [show (-1 : ℝ)*(-(s.re-ν.re)/2) = (s.re-ν.re)/2 by ring]
      rw [show (s.re+ν.re)/2-1 = (ν.re-1)+(s.re-ν.re)/2 by ring,
        Real.rpow_add hv]
      ring

lemma integrable {ν s : ℂ} (h : |ν.re| < s.re) :
    Integrable (Function.uncurry (kernel ν s))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hminus : ν.re < s.re := (le_abs_self _).trans_lt h
  have hplus : 0 < (s.re+ν.re)/2 := by have := (neg_le_abs ν.re).trans_lt h; linarith
  have hm : Measurable (Function.uncurry (kernel ν s)) := by
    unfold Function.uncurry kernel
    fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact integrable_y hminus hv
  · refine ((Real.GammaIntegral_convergent hplus).const_mul
      (1/2 * Real.Gamma ((s.re-ν.re)/2))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (integral_norm_y hminus hv).symm

lemma integral_y {ν s : ℂ} (h : ν.re < s.re) {v : ℝ} (hv : 0 < v) :
    (∫ y : ℝ in Ioi 0, kernel ν s y v) =
      ((1/2 : ℂ) * Complex.Gamma ((s-ν)/2)) *
        (Complex.exp (-(v : ℂ)) * (v : ℂ)^((s+ν)/2-1)) := by
  simp_rw [kernel_eq]
  rw [integral_const_mul, ComplexGaussianMellin.integral
    (by simpa using sub_pos.mpr h) (one_div_pos.mpr hv)]
  push_cast
  rw [one_div_one_div]
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  rw [show (s+ν)/2-1 = (ν-1)+(s-ν)/2 by ring, Complex.cpow_add _ _ hvC]
  ring

lemma integral_integral {ν s : ℂ} (h : |ν.re| < s.re) :
    (∫ y : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0, kernel ν s y v) =
      (1/2 : ℂ) * Complex.Gamma ((s-ν)/2) * Complex.Gamma ((s+ν)/2) := by
  rw [integral_integral_swap (integrable h)]
  calc
    _ = ((1/2 : ℂ) * Complex.Gamma ((s-ν)/2)) *
        ∫ v : ℝ in Ioi 0, Complex.exp (-(v : ℂ)) * (v : ℂ)^((s+ν)/2-1) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun v hv =>
        integral_y ((le_abs_self _).trans_lt h) hv
    _ = _ := by
      congr 1
      have hp : 0 < ((s+ν)/2).re := by
        simp only [div_ofNat_re, add_re]
        have := (neg_le_abs ν.re).trans_lt h
        linarith
      rw [Complex.Gamma_eq_integral hp]
      simp [Complex.GammaIntegral]

end DirichletWeylBound.BesselKMellinKernel
