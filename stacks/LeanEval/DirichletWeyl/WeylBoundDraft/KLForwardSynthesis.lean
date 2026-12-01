module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLPacketLogDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLForwardKernelBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLSynthesisContinuity
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertCompactAPI
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLIntegrableForward

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLForwardSynthesis
open Complex Set MeasureTheory
open scoped ContDiff

lemma log_majorant {C x : ℝ} (hC : 0≤C) (hx : 0<x) :
    (C/(1+|Real.log x|)^3)*(2+|Real.log x|)/x ≤
      2*C*(x*(1+(Real.log x)^2))⁻¹ := by
  have hL := abs_nonneg (Real.log x)
  have hsq : (Real.log x)^2 = |Real.log x|^2 := (sq_abs _).symm
  rw [hsq]
  have h1 : 0<1+|Real.log x| := by positivity
  have h2 : 0<1+|Real.log x|^2 := by positivity
  rw [div_le_iff₀ hx]
  field_simp
  nlinarith [mul_nonneg hC hL, mul_nonneg hC (sq_nonneg |Real.log x|),
    mul_nonneg hC (pow_nonneg hL 3)]

lemma integrable_log_majorant (C : ℝ) :
    IntegrableOn (fun x : ℝ => 2*C*(x*(1+(Real.log x)^2))⁻¹) (Ioi 0) := by
  have h := integrableOn_Ioi_zero_inv_mul_one_add_log_sq (by norm_num : (1:ℝ)≠0)
  simpa only [IntegrableOn, one_mul] using h.const_mul (2*C)

/-- The genuine spatial K-zero majorant is integrable for a smooth compact spectral packet. -/
theorem integrable_majorant {a b : ℝ} (ha : 0<a) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : Function.support h ⊆ Icc a b) :
    Integrable (fun x : PositiveWeightedL2Core.Positive =>
      ‖KLCompactIsometry.synthesis h x‖*‖BesselK.K 0 x‖) KLHilbertMeasures.spatial := by
  rw [KLHilbertMeasures.integrable_spatial
    (fun x : ℝ => ‖KLCompactIsometry.synthesis h x‖*‖BesselK.K 0 x‖)]
  obtain ⟨C,hC,hB⟩ := KLPacketLogDecay.global_log_decay ha h hh hc hs
  apply (integrable_log_majorant C).mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    have hf := KLSynthesisContinuity.continuousOn_synthesis ha hh.continuous hc hs
    have hk : ContinuousOn (fun x : ℝ => BesselK.K 0 x) (Ioi 0) := by
      intro x hx
      exact (BesselK.hasDerivAt_K_x 0 hx).continuousAt.continuousWithinAt
    exact (continuousOn_const.div continuousOn_id (fun x hx => hx.ne')).mul (hf.norm.mul hk.norm)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [KLHilbertMeasures.spatialWeight, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hx.le)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
    have hK : ‖BesselK.K 0 x‖ ≤ 2+|Real.log x| := by
      simpa using KLForwardKernelBounds.imaginary_global 0 hx
    calc
      _ = (‖KLCompactIsometry.synthesis h x‖*‖BesselK.K 0 x‖)/x := by ring
      _ ≤ (C/(1+|Real.log x|)^3)*(2+|Real.log x|)/x := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hB x hx) hK (norm_nonneg _) (by positivity)) hx.le
      _ ≤ _ := log_majorant hC hx

lemma continuous_positive {a b : ℝ} (ha : 0<a) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : Function.support h ⊆ Icc a b) :
    Continuous (fun x : PositiveWeightedL2Core.Positive => KLCompactIsometry.synthesis h x) :=
  (KLSynthesisContinuity.continuousOn_synthesis ha hh.continuous hc hs).comp_continuous
    continuous_subtype_val (fun x => x.property)

/-- Absolute convergence of the literal ambient forward integral, for every real order. -/
theorem integrable_forward {a b : ℝ} (ha : 0<a) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : Function.support h ⊆ Icc a b) (t : ℝ) :
    IntegrableOn (fun x : ℝ => KLCompactIsometry.synthesis h x * BesselK.K (I*t) x / (x:ℂ))
      (Ioi 0) := by
  have H := KLIntegrableForward.integrable_kernel (continuous_positive ha h hh hc hs)
    (integrable_majorant ha h hh hc hs) t
  rw [KLHilbertMeasures.integrable_spatial
    (fun x : ℝ => KLCompactIsometry.synthesis h x * BesselK.K (I*t) x)] at H
  convert H using 1
  funext x
  simp only [KLHilbertMeasures.spatialWeight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  ring

/-- Continuity is obtained from one integrable order-uniform majorant. -/
theorem continuous_forward {a b : ℝ} (ha : 0<a) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : Function.support h ⊆ Icc a b) :
    Continuous (KLHilbertCompactAPI.forwardIntegral (KLCompactIsometry.synthesis h)) := by
  have H := KLIntegrableForward.continuous_raw (continuous_positive ha h hh hc hs)
    (integrable_majorant ha h hh hc hs)
  have he : KLIntegrableForward.raw (fun x : PositiveWeightedL2Core.Positive =>
      KLCompactIsometry.synthesis h x) =
      KLHilbertCompactAPI.forwardIntegral (KLCompactIsometry.synthesis h) := by
    funext t
    exact KLIntegrableForward.raw_eq_integral _ t
  rw [he] at H
  exact H

end DirichletWeylBound.KLForwardSynthesis
