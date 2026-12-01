module
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaProbabilityKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GammaProbabilityCoefficient
open Complex MeasureTheory Set Filter GammaProbabilityKernel
open scoped Topology

lemma continuous_reciprocal_gamma : Continuous (fun e : ℝ => (Real.Gamma e)⁻¹) := by
  have h := Complex.continuous_re.comp ((Complex.differentiable_one_div_Gamma.continuous).comp Complex.continuous_ofReal)
  simpa only [Function.comp_def,Complex.Gamma_ofReal,←Complex.ofReal_inv,Complex.ofReal_re] using h

lemma continuous_coefficient : Continuous coefficient := by
  have hp : Continuous (fun e : ℝ => (2:ℝ)^(2*e)) := by fun_prop (disch := norm_num)
  have hg := continuous_reciprocal_gamma.comp (continuous_const.mul continuous_id : Continuous (fun e : ℝ => 2*e))
  have h := ((hp.mul_const ((2*Real.pi)⁻¹)).mul hg)
  change Continuous (fun e : ℝ => (2:ℝ)^(2*e)*(2*Real.pi)⁻¹*(Real.Gamma (2*e))⁻¹) at h
  convert h using 1
  funext e
  simp only [coefficient,div_eq_mul_inv,mul_inv_rev]
  ring

lemma coefficient_zero : coefficient 0=0 := by simp [coefficient]

/-- The vanishing reciprocal Gamma normalizer controls all tails. -/
theorem tendsto_coefficient_zero : Tendsto coefficient (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [coefficient_zero] using (continuous_coefficient.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds

lemma uniform_norm_sq_away {C e d v : ℝ} (hC : 0<C)
    (hbound : Real.Gamma (e+1)≤C) (he : 0<e) (hd : 0<d) (hv : d≤|v|) :
    ‖Gamma ((e:ℂ)+I*v)‖^2≤C^2/d^2 := by
  have hg := GammaProbabilityBounds.weighted_norm_sq he v
  have hgp := Real.Gamma_pos_of_pos (by linarith : 0<e+1)
  have hgC : Real.Gamma (e+1)^2≤C^2 := by nlinarith
  have hdv : d^2≤v^2 := by nlinarith [sq_abs v]
  apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
  have h := mul_le_mul_of_nonneg_right hdv (sq_nonneg ‖Gamma ((e:ℂ)+I*v)‖)
  nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg ‖Gamma ((e:ℂ)+I*v)‖)]

lemma uniform_kernel_away {C e d v : ℝ} (hC : 0<C)
    (hbound : Real.Gamma (e+1)≤C) (he : 0<e) (hd : 0<d) (hv : d≤|v|) :
    kappa e v≤coefficient e*(C^2/d^2) :=
  mul_le_mul_of_nonneg_left (uniform_norm_sq_away hC hbound he hd hv) (coefficient_pos he).le

lemma uniform_norm_sq_tail {C e d v : ℝ} (hC : 0<C)
    (hbound : Real.Gamma (e+1)≤C) (he : 0<e) (hd : 0<d) (hv : d≤|v|) :
    ‖Gamma ((e:ℂ)+I*v)‖^2≤(C^2/d^2+C^2)*(1+v^2)⁻¹ := by
  have h₁ := uniform_norm_sq_away hC hbound he hd hv
  have h₂ := GammaProbabilityBounds.weighted_norm_sq he v
  have hg : Real.Gamma (e+1)^2≤C^2 := by
    have := Real.Gamma_pos_of_pos (by linarith : 0<e+1)
    nlinarith
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0<1+v^2)).mpr
  nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg ‖Gamma ((e:ℂ)+I*v)‖)]

end DirichletWeylBound.GammaProbabilityCoefficient
