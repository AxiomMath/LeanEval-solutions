module
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaProbabilityConcentration
public import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GammaApproximateIdentity
open Complex MeasureTheory Set Filter Metric GammaProbabilityKernel GammaProbabilityConcentration
open scoped Topology

/-- Integration against the actual normalized Gamma kernel recovers any integrable function
continuous at zero. -/
theorem tendsto_integral {g : ℝ → ℂ} (hg : Integrable g) (hc : ContinuousAt g 0) :
    Tendsto (fun e => ∫v:ℝ,(kappa e v:ℂ)*g v) (𝓝[>] (0:ℝ)) (𝓝 (g 0)) := by
  have hn : ∀ᶠ e : ℝ in 𝓝[>] 0,∀v,0≤kappa e v := by
    filter_upwards [eventually_parameter] with e he v using nonneg he.1 v
  have hm : ∀ᶠ e : ℝ in 𝓝[>] 0,AEStronglyMeasurable (kappa e) := by
    filter_upwards [eventually_parameter] with e he using (integrable he.1).aestronglyMeasurable
  simpa only [Complex.real_smul] using
    tendsto_integral_peak_smul_of_integrable_of_tendsto (μ := volume)
      (t := ball (0:ℝ) 1) isOpen_ball.measurableSet (ball_mem_nhds 0 (by norm_num))
      measure_ball_lt_top.ne hn (fun u hu hzero => tendsto_uniformly hu hzero)
      (tendsto_integral_ball (by norm_num)) hm hg hc

/-- The compact-continuous version needed for genuine KL spectral packets. -/
theorem tendsto_integral_compact {g : ℝ → ℂ} (hg : Continuous g) (hcompact : HasCompactSupport g) :
    Tendsto (fun e => ∫v:ℝ,(kappa e v:ℂ)*g v) (𝓝[>] (0:ℝ)) (𝓝 (g 0)) :=
  tendsto_integral (hg.integrable_of_hasCompactSupport hcompact) hg.continuousAt

lemma integrable_compact {e : ℝ} (he : 0<e) {g : ℝ → ℂ}
    (hg : Continuous g) (hcompact : HasCompactSupport g) :
    Integrable (fun v:ℝ => (kappa e v:ℂ)*g v) := by
  apply ((Complex.continuous_ofReal.comp (continuous he)).mul hg).integrable_of_hasCompactSupport
  exact hcompact.mul_left

/-- The half-difference kernel has mass two in the second spectral variable. -/
lemma integral_half_difference (e t : ℝ) (g : ℝ → ℂ) :
    (∫r:ℝ,(kappa e ((t-r)/2):ℂ)*g r)=
      (2:ℂ)*(∫v:ℝ,(kappa e v:ℂ)*g (t-2*v)) := by
  have h := Measure.integral_comp_mul_left
    (fun r:ℝ => (kappa e ((t-(t+r))/2):ℂ)*g (t+r)) (-2)
  have hs : (fun v:ℝ => (kappa e ((t-(t+(-2)*v))/2):ℂ)*g (t+(-2)*v))=
      (fun v:ℝ => (kappa e v:ℂ)*g (t-2*v)) := by
    funext v
    rw [show (t-(t+(-2)*v))/2=v by ring,show t+(-2)*v=t-2*v by ring]
  rw [hs] at h
  have ht := integral_add_left_eq_self t
    (f := fun r:ℝ => (kappa e ((t-r)/2):ℂ)*g r) (μ := volume)
  rw [ht] at h
  norm_num [Complex.real_smul] at h
  linear_combination -2*h

/-- The exact Jacobian two in the KL half-order-difference limit. -/
theorem tendsto_integral_half_difference {g : ℝ → ℂ} (hg : Integrable g)
    (t : ℝ) (hc : ContinuousAt g t) :
    Tendsto (fun e => ∫r:ℝ,(kappa e ((t-r)/2):ℂ)*g r)
      (𝓝[>] (0:ℝ)) (𝓝 ((2:ℂ)*g t)) := by
  have hi : Integrable (fun v:ℝ => g (t-2*v)) := by
    have h := (hg.comp_add_left t).comp_mul_left' (by norm_num : (-2:ℝ)≠0)
    convert h using 1
    funext v
    congr 1
    ring
  have hc' : ContinuousAt (fun v:ℝ => g (t-2*v)) 0 := by
    exact (show ContinuousAt g (t-2*0) by simpa using hc).comp (f := fun v:ℝ => t-2*v)
      (by fun_prop : ContinuousAt (fun v:ℝ => t-2*v) 0)
  have h := (tendsto_integral hi hc').const_mul (2:ℂ)
  simpa only [integral_half_difference,mul_zero,sub_zero] using h

end DirichletWeylBound.GammaApproximateIdentity
