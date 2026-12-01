module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OffCuspScalarPair
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectedFourierPair

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OffCuspScalarMellinPair
open Complex MeasureTheory Set ReflectedFourierPair OffCuspMellinMultiplier
open scoped ComplexConjugate FourierTransform ContDiff

lemma continuous_spectralPair (g h : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {a b e f : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc e f) (α : ℝ) :
    Continuous (spectralPair g h α) := by
  have H (v : ℝ → ℂ) (hv : ContDiff ℝ ∞ v) {a b : ℝ} (hs : Function.support v ⊆ Icc a b) :
      Continuous (𝓕 (tilt v α)) := by
    simpa only [SchwartzMap.fourier_coe,CompactFourierPairing.coe_schwartz] using
      (𝓕 (CompactFourierPairing.schwartz (tilt v α) (smooth_tilt v hv α) ((support_tilt v α).trans hs))).continuous
  exact (H h hh hhs).mul (Complex.continuous_conj.comp ((H g hg hgs).comp continuous_neg))

/-- The literal scalar Mellin integrand before the absolutely convergent horizontal swap. -/
def spectralKernel (g h : ℝ → ℂ) (c σ : ℝ) (p : ℝ × ℝ) : ℂ :=
  spectralPair g h (σ-1/2) p.2 * (((|c|:ℝ):ℂ)^(-(2*line σ p.2))) *
    EisensteinKernel.unitKernel (line σ p.2) p.1

lemma continuous_spectralKernel (g h : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {a b e f : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc e f)
    {c : ℝ} (hc : c ≠ 0) (σ : ℝ) : Continuous (spectralKernel g h c σ) := by
  have hline : Continuous (fun p : ℝ × ℝ=>line σ p.2) := by unfold line; fun_prop
  have hp : Continuous (fun p : ℝ × ℝ=>((|c|:ℝ):ℂ)^(-(2*line σ p.2))) :=
    Continuous.cpow continuous_const ((continuous_const.mul hline).neg)
      (fun _=>Complex.ofReal_mem_slitPlane.mpr (abs_pos.mpr hc))
  have hu : Continuous (fun p : ℝ × ℝ=>EisensteinKernel.unitKernel (line σ p.2) p.1) := by
    apply Continuous.cpow (by fun_prop) hline.neg
    intro p
    exact Complex.ofReal_mem_slitPlane.mpr (by positivity)
  exact ((continuous_spectralPair g h hg hh hgs hhs _).comp continuous_snd).mul hp |>.mul hu

/-- A product L1 majorant justifies the horizontal/Fourier swap on every Re(s)>1/2 contour. -/
lemma integrable_spectralKernel (g h : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {a b e f : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc e f)
    {c : ℝ} (hc : c ≠ 0) {σ : ℝ} (hσ : 1/2 < σ) : Integrable (spectralKernel g h c σ) := by
  have hU : Integrable (fun u : ℝ=>(1+u^2)^(-σ)) := by
    simpa only [EisensteinKernel.norm_unitKernel,Complex.ofReal_re] using
      (EisensteinKernel.integrable_unitKernel (s:=(σ:ℂ)) hσ).norm
  have hP := (integrable_spectralPair g h hg hh hgs hhs (σ-1/2)).norm
  apply ((hU.mul_prod hP).const_mul (|c|^(-(2*σ)))).mono'
    (continuous_spectralKernel g h hg hh hgs hhs hc σ).aestronglyMeasurable
  filter_upwards [] with p
  simp only [spectralKernel,norm_mul,norm_power c σ p.2 hc,OffCuspMellinMultiplier.norm_unitKernel]
  exact le_of_eq (by ring)

/-- Exact scalar reflected Mellin pairing, with the proved gamma factor and frequency convention. -/
theorem integral_kernel (g h : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {a b e f : ℝ} (hgs : Function.support g ⊆ Icc a b) (hhs : Function.support h ⊆ Icc e f)
    {c : ℝ} (hc : c ≠ 0) {σ : ℝ} (hσ : 1/2 < σ) :
    (∫ r, h r*OffCuspScalarKernel.kernel g c r)=
      ∫ ξ, spectralPair g h (σ-1/2) ξ * (((|c|:ℝ):ℂ)^(-(2*line σ ξ))) *
        ((Real.sqrt Real.pi:ℂ)*Gamma (line σ ξ-1/2)/Gamma (line σ ξ)) := by
  rw [OffCuspScalarPair.integral_kernel g h hg.continuous hh.continuous hgs hhs]
  simp_rw [tilted_integral_reflection g h hg hh hgs hhs (σ-1/2)]
  calc
    _ = ∫ u : ℝ, ∫ ξ : ℝ, spectralKernel g h c σ (u,ξ) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with u
      rw [←integral_const_mul,←integral_const_mul,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with ξ
      calc
        _ = spectralPair g h (σ-1/2) ξ *
            (((|c|⁻¹:ℝ):ℂ)*(Real.exp (-Real.log (1+u^2)/2):ℂ)*
              (Real.exp (-(σ-1/2)*offset c u):ℂ)*conj (LogarithmicTranslationFourier.phase (offset c u) ξ)) := by ring
        _ = _ := by rw [multiplier_eq hc]; unfold spectralKernel; ring
    _ = ∫ ξ : ℝ, ∫ u : ℝ, spectralKernel g h c σ (u,ξ) :=
      integral_integral_swap (integrable_spectralKernel g h hg hh hgs hhs hc hσ)
    _ = _ := by
      simp only [spectralKernel,integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [EisensteinKernel.integral_unitKernel (by rwa [line_re])]

end DirichletWeylBound.OffCuspScalarMellinPair
