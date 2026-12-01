module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLForwardSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogSchwartzSeed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLLogSchwartzForward
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures
open scoped SchwartzMap

def value (F : 𝓢(ℝ,ℂ)) (x : ℝ) : ℂ := F (Real.log x)

lemma continuous_positive (F : 𝓢(ℝ,ℂ)) : Continuous (fun x : Positive => value F x) :=
  F.continuous.comp (continuous_subtype_val.log (fun x => x.property.ne'))

/-- A genuine logarithmic Schwartz profile supplies the global integrable K-zero majorant. -/
theorem integrable_majorant (F : 𝓢(ℝ,ℂ)) :
    Integrable (fun x : Positive => ‖value F x‖*‖BesselK.K 0 x‖) spatial := by
  rw [integrable_spatial (fun x : ℝ => ‖value F x‖*‖BesselK.K 0 x‖)]
  obtain ⟨C,hC,hB⟩ := LogSchwartzSeed.polynomial_envelope F 3
  apply (KLForwardSynthesis.integrable_log_majorant C).mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    have hf : ContinuousOn (value F) (Ioi 0) := F.continuous.comp_continuousOn
      (Real.continuousOn_log.mono (fun x hx => hx.ne'))
    have hk : ContinuousOn (fun x : ℝ => BesselK.K 0 x) (Ioi 0) := by
      intro x hx
      exact (BesselK.hasDerivAt_K_x 0 hx).continuousAt.continuousWithinAt
    exact (continuousOn_const.div continuousOn_id (fun x hx => hx.ne')).mul (hf.norm.mul hk.norm)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [spatialWeight, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hx.le)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
    have hf : ‖value F x‖ ≤ C/(1+|Real.log x|)^3 := by
      rw [le_div_iff₀ (by positivity : 0<(1+|Real.log x|)^3)]
      simpa only [value,mul_comm] using hB (Real.log x)
    have hK : ‖BesselK.K 0 x‖≤2+|Real.log x| := by
      simpa using KLForwardKernelBounds.imaginary_global 0 hx
    calc
      _ = (‖value F x‖*‖BesselK.K 0 x‖)/x := by ring
      _ ≤ (C/(1+|Real.log x|)^3)*(2+|Real.log x|)/x :=
        div_le_div_of_nonneg_right (mul_le_mul hf hK (norm_nonneg _) (by positivity)) hx.le
      _ ≤ _ := KLForwardSynthesis.log_majorant hC hx

theorem integrable_forward (F : 𝓢(ℝ,ℂ)) (t : ℝ) :
    IntegrableOn (fun x : ℝ => value F x*BesselK.K (I*t) x/(x:ℂ)) (Ioi 0) := by
  have H := KLIntegrableForward.integrable_kernel (continuous_positive F) (integrable_majorant F) t
  rw [integrable_spatial (fun x : ℝ => value F x*BesselK.K (I*t) x)] at H
  convert H using 1
  funext x
  simp only [spatialWeight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  ring

theorem continuous_forward (F : 𝓢(ℝ,ℂ)) :
    Continuous (KLHilbertCompactAPI.forwardIntegral (value F)) := by
  have H := KLIntegrableForward.continuous_raw (continuous_positive F) (integrable_majorant F)
  have he : KLIntegrableForward.raw (fun x : Positive => value F x) =
      KLHilbertCompactAPI.forwardIntegral (value F) := by
    funext t
    exact KLIntegrableForward.raw_eq_integral _ t
  rw [he] at H
  exact H

end DirichletWeylBound.KLLogSchwartzForward
