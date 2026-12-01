module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKAsymptoticScalar
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKRescaledIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BesselKLargeAsymptotic
open Complex MeasureTheory Filter BesselKAsymptoticScalar BesselKRescaledIntegral
open scoped Topology

lemma tendsto_kernel (ν : ℂ) (v : ℝ) :
    Tendsto (fun x : ℝ => kernel ν x v) atTop (𝓝 ((Real.exp (-(1/2)*v^2) : ℝ) : ℂ)) := by
  have h1 := (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_quadratic v)).neg
  have h2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_div_sqrt v)).const_mul ν
  have h := Complex.continuous_exp.continuousAt.tendsto.comp (h1.add h2)
  convert h using 1
  · rfl
  · simp only [Complex.ofReal_zero,mul_zero,add_zero,← Complex.ofReal_neg,← Complex.ofReal_exp]
    congr 3
    ring

lemma gaussian_mass :
    (1/2 : ℂ)*(∫v : ℝ, ((Real.exp (-(1/2)*v^2) : ℝ) : ℂ)) =
      ((Real.sqrt (Real.pi/2) : ℝ) : ℂ) := by
  rw [integral_complex_ofReal,integral_gaussian]
  have he : (1/2 : ℝ)*Real.sqrt (Real.pi/(1/2))=Real.sqrt (Real.pi/2) := by
    have hp := Real.pi_pos
    have hs := Real.sq_sqrt (show 0 ≤ Real.pi/(1/2) by positivity)
    have ht := Real.sq_sqrt (show 0 ≤ Real.pi/2 by positivity)
    have hs0 := Real.sqrt_nonneg (Real.pi/(1/2))
    have ht0 := Real.sqrt_nonneg (Real.pi/2)
    nlinarith
  simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
    congrArg (fun r : ℝ => (r : ℂ)) he

/-- The conventional fixed-order large-positive-argument asymptotic of the original K integral. -/
theorem tendsto_scaled_K (ν : ℂ) :
    Tendsto (fun x : ℝ => ((Real.sqrt x*Real.exp x : ℝ) : ℂ)*BesselK.K ν x)
      atTop (𝓝 ((Real.sqrt (Real.pi/2) : ℝ) : ℂ)) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := atTop) (F := kernel ν)
    (f := fun v : ℝ => ((Real.exp (-(1/2)*v^2) : ℝ) : ℂ))
    (fun v : ℝ => Real.exp (ν.re^2)*Real.exp (-(1/4)*v^2))
    (Eventually.of_forall fun x => (continuous_kernel ν x).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact Eventually.of_forall (norm_kernel_le ν hx))
    (integrable_majorant ν) (Eventually.of_forall (tendsto_kernel ν))
  have hh := h.const_mul (1/2 : ℂ)
  rw [gaussian_mass] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (integral_eq ν hx).symm

end DirichletWeylBound.BesselKLargeAsymptotic
