module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLSpatialKernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLForwardKernelBounds
open Complex Set MeasureTheory

lemma exponential_reciprocal {z : ℝ} (hz : 0 < z) : Real.exp (-z) ≤ 1/z := by
  rw [le_div_iff₀ hz]
  calc
    _ = z*Real.exp (-z) := mul_comm _ _
    _ ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one z
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)

lemma kernel_tail_bound {x : ℝ} (hx : 0<x) (u : ℝ) :
    Real.exp (-x*Real.cosh u) ≤ (2/x)*Real.exp (-u) := by
  have hz : 0 < x*Real.cosh u := mul_pos hx (Real.cosh_pos _)
  have hc : Real.exp u/2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-u)]
  calc
    _ = Real.exp (-(x*Real.cosh u)) := by congr 1; ring
    _ ≤ 1/(x*Real.cosh u) := exponential_reciprocal hz
    _ ≤ 1/(x*(Real.exp u/2)) := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hc hx.le)
    _ = _ := by rw [Real.exp_neg]; ring

lemma integrable_zero_kernel {x : ℝ} (hx : 0<x) :
    Integrable (fun u : ℝ => Real.exp (-x*Real.cosh u)) := by
  simpa only [BesselK.norm_integrand, zero_re, zero_mul, add_zero] using
    (BesselK.integrable_integrand 0 hx).norm

/-- The true order-zero kernel has a logarithmic bound at the singular spatial endpoint. -/
theorem zero_small_x {x : ℝ} (hx : 0<x) (hx1 : x≤1) :
    ‖BesselK.K 0 x‖ ≤ 2+|Real.log x| := by
  let L : ℝ := -Real.log x
  have hL : 0≤L := neg_nonneg.mpr (Real.log_nonpos hx.le hx1)
  have hi := integrable_zero_kernel hx
  have hsplit := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := L)
    hi.integrableOn hi.integrableOn
  have hcentral : (∫ u : ℝ in 0..L, Real.exp (-x*Real.cosh u)) ≤ L := by
    have hconst : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 L := intervalIntegrable_const
    have h := intervalIntegral.integral_mono_on hL hi.intervalIntegrable hconst
      (fun u hu => Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos u]))
    simpa using h
  have htail : (∫ u : ℝ in Ioi L, Real.exp (-x*Real.cosh u)) ≤ 2 := by
    have h := integral_mono_ae hi.integrableOn
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) L).const_mul (2/x))
      (Filter.Eventually.of_forall (fun u => by simpa only [neg_one_mul] using kernel_tail_bound hx u))
    simp only [neg_one_mul] at h
    rw [integral_const_mul, integral_exp_neg_Ioi] at h
    simpa only [L, neg_neg, Real.exp_log hx, div_mul_cancel₀ _ hx.ne'] using h
  have hK := BesselK.K_imaginary_order_cosine_Ioi 0 hx
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Real.cos_zero, mul_one] at hK
  rw [hK, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le))]
  rw [← hsplit]
  have hl : |Real.log x|=L := abs_of_nonpos (Real.log_nonpos hx.le hx1)
  rw [hl]
  linarith

/-- Uniformity in imaginary order is retained, including order zero. -/
theorem imaginary_small_x (t : ℝ) {x : ℝ} (hx : 0<x) (hx1 : x≤1) :
    ‖BesselK.K (I*t) x‖ ≤ 2+|Real.log x| :=
  (KLSpatialKernel.norm_K_le_zero t hx).trans (zero_small_x hx hx1)

lemma norm_zero_eq_integral {x : ℝ} (hx : 0<x) :
    ‖BesselK.K 0 x‖ = ∫ u : ℝ in Ioi 0, Real.exp (-x*Real.cosh u) := by
  have hK := BesselK.K_imaginary_order_cosine_Ioi 0 hx
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Real.cos_zero, mul_one] at hK
  rw [hK, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le))]

/-- A single logarithmic majorant holds for every imaginary order and every positive x. -/
theorem imaginary_global (t : ℝ) {x : ℝ} (hx : 0<x) :
    ‖BesselK.K (I*t) x‖ ≤ 2+|Real.log x| := by
  by_cases hx1 : x≤1
  · exact imaginary_small_x t hx hx1
  have hmono : ‖BesselK.K 0 x‖ ≤ ‖BesselK.K 0 1‖ := by
    rw [norm_zero_eq_integral hx, norm_zero_eq_integral zero_lt_one]
    apply integral_mono_ae (integrable_zero_kernel hx).integrableOn
      (integrable_zero_kernel zero_lt_one).integrableOn
    apply Filter.Eventually.of_forall
    intro u
    apply Real.exp_le_exp.mpr
    nlinarith [Real.cosh_pos u]
  have hone : ‖BesselK.K 0 1‖ ≤ 2 := by simpa using zero_small_x zero_lt_one le_rfl
  exact ((KLSpatialKernel.norm_K_le_zero t hx).trans (hmono.trans hone)).trans
    (le_add_of_nonneg_right (abs_nonneg _))

end DirichletWeylBound.KLForwardKernelBounds
