module

public import Mathlib.Analysis.MellinTransform

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.MellinDilationSeries

open Complex MeasureTheory Set
open scoped ENNReal

lemma kernel_scale (f : ℝ → ℂ) (s : ℂ) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    (y : ℂ)^(s-1)*f (c*y) =
      (c : ℂ)^(1-s) * (((c*y : ℝ) : ℂ)^(s-1)*f (c*y)) := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hy.le]
  have hp : (c : ℂ)^(1-s)*(c : ℂ)^(s-1)=1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hc.ne')]
    simp
  linear_combination -(y : ℂ)^(s-1)*f (c*y)*hp

lemma integral_norm_scale (f : ℝ → ℂ) (s : ℂ) {c : ℝ} (hc : 0 < c) :
    (∫ y : ℝ in Ioi 0, ‖(y : ℂ)^(s-1)*f (c*y)‖) =
      c^(-s.re) * ∫ y : ℝ in Ioi 0, ‖(y : ℂ)^(s-1)*f y‖ := by
  calc
    _ = c^(1-s.re) * ∫ y : ℝ in Ioi 0, ‖((c*y : ℝ) : ℂ)^(s-1)*f (c*y)‖ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      rw [kernel_scale f s hc hy, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hc]
      simp
    _ = _ := by
      rw [integral_comp_mul_left_Ioi (fun y : ℝ => ‖(y : ℂ)^(s-1)*f y‖) 0 hc,
        mul_zero, smul_eq_mul, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hc]
      congr 2; ring

variable {ι : Type*} [Countable ι]

lemma integrable_tsum_of_norm {g : ι → ℝ → ℂ} {μ : Measure ℝ}
    (hi : ∀ i, Integrable (g i) μ) (hs : Summable (fun i => ∫ y, ‖g i y‖ ∂μ)) :
    Integrable (fun y => ∑' i, g i y) μ := by
  have hfinite : (∑' i, ∫⁻ y, ‖g i y‖ₑ ∂μ) ≠ ∞ := by
    have he (i : ι) : (∫⁻ y, ‖g i y‖ₑ ∂μ) = ‖∫ y, ‖g i y‖ ∂μ‖ₑ := by
      dsimp [enorm]
      rw [lintegral_coe_eq_integral _ (hi i).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
        Real.norm_of_nonneg (integral_nonneg (fun y => norm_nonneg (g i y)))]
      simp only [coe_nnnorm]
    rw [funext he]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)
  refine ⟨(AEMeasurable.tsum (fun i => (hi i).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  apply lt_of_le_of_lt (lintegral_mono (fun y => enorm_tsum_le_tsum_enorm))
  rw [lintegral_tsum (fun i => (hi i).aestronglyMeasurable.enorm)]
  exact hfinite.lt_top

lemma integrable_term {f : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s)
    (A : ℂ) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun y : ℝ => (y : ℂ)^(s-1)*(A*f (p*y))) (Ioi 0) := by
  have h := ((MellinConvergent.comp_mul_left hp).mpr hf).const_smul A
  simpa only [MellinConvergent, smul_eq_mul] using h

omit [Countable ι] in
lemma summable_integral_norm {f : ℝ → ℂ} (s : ℂ) {A : ι → ℂ} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hA : Summable (fun i => ‖A i‖*(p i)^(-s.re))) :
    Summable (fun i => ∫ y : ℝ in Ioi 0, ‖(y : ℂ)^(s-1)*(A i*f (p i*y))‖) := by
  refine Summable.congr (hA.mul_right (∫ y : ℝ in Ioi 0, ‖(y : ℂ)^(s-1)*f y‖)) fun i => ?_
  symm
  simp_rw [mul_left_comm _ (A i), norm_mul (A i), integral_const_mul]
  rw [integral_norm_scale f s (hp i)]
  ring

/-- The actual sum of positive dilates has an absolutely convergent Mellin integral. -/
theorem convergent {f : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s)
    {A : ι → ℂ} {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hA : Summable (fun i => ‖A i‖*(p i)^(-s.re))) :
    MellinConvergent (fun y : ℝ => ∑' i, A i*f (p i*y)) s := by
  have hi := integrable_tsum_of_norm (fun i => integrable_term hf (A i) (hp i))
    (summable_integral_norm s hp hA)
  simpa only [MellinConvergent, IntegrableOn, smul_eq_mul, tsum_mul_left] using hi

/-- Exact Mellin/Dirichlet interchange for any absolutely Mellin-integrable kernel. -/
theorem hasSum {f : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s)
    {A : ι → ℂ} {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hA : Summable (fun i => ‖A i‖*(p i)^(-s.re))) :
    HasSum (fun i => A i*(p i : ℂ)^(-s)*mellin f s)
      (mellin (fun y : ℝ => ∑' i, A i*f (p i*y)) s) := by
  have h := hasSum_integral_of_summable_integral_norm
    (fun i => integrable_term hf (A i) (hp i)) (summable_integral_norm s hp hA)
  have he (i : ι) :
      (∫ y : ℝ in Ioi 0, (y : ℂ)^(s-1)*(A i*f (p i*y))) =
        A i*(p i : ℂ)^(-s)*mellin f s := by
    simp_rw [mul_left_comm _ (A i)]
    rw [integral_const_mul]
    change A i*mellin (fun y : ℝ => f (p i*y)) s = _
    rw [mellin_comp_mul_left f s (hp i), smul_eq_mul]
    ring
  simpa only [he, mellin, smul_eq_mul, tsum_mul_left] using h

end DirichletWeylBound.MellinDilationSeries
