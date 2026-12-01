module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLCompactIsometry
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLPacketFourier
open Complex Set MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

lemma inverse_fourier_rescaled (g : 𝓢(ℝ, ℂ)) (u : ℝ) :
    (𝓕⁻ g) (u/(2*Real.pi)) = ∫ t : ℝ, g t * Complex.exp (I*(t:ℂ)*(u:ℂ)) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [mul_comm (Complex.exp _) (g t)]
  congr 2
  push_cast
  field_simp

lemma integrable_kernel (g : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 0 < x) :
    Integrable (fun p : ℝ × ℝ => g p.1 * BesselK.integrand (I*(p.1:ℂ)) x p.2) := by
  have hz : Integrable (fun u : ℝ => Real.exp (-x*Real.cosh u)) := by
    simpa only [BesselK.norm_integrand, zero_re, zero_mul, add_zero] using
      (BesselK.integrable_integrand 0 hx).norm
  rw [Measure.volume_eq_prod]
  apply (g.integrable.norm.mul_prod hz).mono'
  · apply Continuous.aestronglyMeasurable
    unfold BesselK.integrand
    fun_prop
  · apply Filter.Eventually.of_forall
    intro p
    change ‖g p.1 * BesselK.integrand (I*(p.1:ℂ)) x p.2‖ ≤
      ‖g p.1‖ * Real.exp (-x*Real.cosh p.2)
    simp [BesselK.norm_integrand]

/-- Exact Fubini identity for the genuine K kernel, with the Fourier scale and Jacobian retained. -/
theorem packet_eq (g : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 0 < x) :
    KLPacketFubini.packet g x = (Real.pi : ℂ) * ∫ u : ℝ,
      (Real.exp (-x*Real.cosh (2*Real.pi*u)) : ℂ) * (𝓕⁻ g) u := by
  have hi := integrable_kernel g hx
  rw [Measure.volume_eq_prod] at hi
  have hswap := integral_integral_swap (f := fun t u : ℝ => g t * BesselK.integrand (I*(t:ℂ)) x u) hi
  have ht (t : ℝ) : g t * BesselK.K (I*(t:ℂ)) x =
      (1/2:ℂ) * ∫ u : ℝ, g t * BesselK.integrand (I*(t:ℂ)) x u := by
    rw [BesselK.K, integral_const_mul]
    ring
  have hu (u : ℝ) : (∫ t : ℝ, g t * BesselK.integrand (I*(t:ℂ)) x u) =
      (Real.exp (-x*Real.cosh u) : ℂ) * (𝓕⁻ g) (u/(2*Real.pi)) := by
    rw [inverse_fourier_rescaled, ← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    rw [BesselK.integrand, Complex.exp_add, ← Complex.ofReal_cosh]
    rw [show -(x:ℂ)*(Real.cosh u:ℂ) = ((-x*Real.cosh u:ℝ):ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    ring
  let F : ℝ → ℂ := fun u => (Real.exp (-x*Real.cosh (2*Real.pi*u)) : ℂ)*(𝓕⁻ g) u
  have hscale : (∫ u : ℝ, (Real.exp (-x*Real.cosh u) : ℂ)*(𝓕⁻ g) (u/(2*Real.pi))) =
      (2*Real.pi:ℝ) • ∫ u : ℝ, F u := by
    have h := Measure.integral_comp_div F (2*Real.pi)
    rw [abs_of_pos (by positivity : 0 < 2*Real.pi)] at h
    convert h using 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u
    dsimp [F]
    congr 4
    field_simp
  unfold KLPacketFubini.packet
  simp_rw [ht]
  rw [integral_const_mul, hswap]
  simp_rw [hu]
  rw [hscale, Complex.real_smul]
  dsimp [F]
  push_cast
  ring

/-- Fourier inversion evaluates the integral of the inverse transform at the original origin. -/
lemma integral_inverse (g : 𝓢(ℝ, ℂ)) : (∫ u : ℝ, (𝓕⁻ g) u) = g 0 := by
  have h := congrArg (fun f : 𝓢(ℝ, ℂ) => f 0) (show (𝓕 (𝓕⁻ g) : 𝓢(ℝ, ℂ)) = g from FourierTransform.fourier_fourierInv_eq g)
  rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at h
  simpa only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_smul] using h

/-- The actual weighted compact spectral amplitude as a Schwartz function. -/
def spectralSchwartz (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) : 𝓢(ℝ, ℂ) :=
  (KLSpectralPacketLimit.compact_weighted hc).toSchwartzMap (by
    unfold KLSpectralPacketLimit.weighted KLSpectralPacketLimit.weight
    exact (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => t*Real.sinh (Real.pi*t)))).mul hh)

lemma spectralSchwartz_apply (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (t : ℝ) :
    spectralSchwartz h hh hc t = KLSpectralPacketLimit.weighted h t := rfl

lemma integral_spectral_inverse (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    (∫ u : ℝ, (𝓕⁻ (spectralSchwartz h hh hc)) u) = 0 := by
  rw [integral_inverse, spectralSchwartz_apply]
  simp [KLSpectralPacketLimit.weighted, KLSpectralPacketLimit.weight]

/-- True synthesis as a hyperbolic Laplace cutoff applied to an inverse Fourier Schwartz function. -/
theorem synthesis_eq {a b : ℝ} (ha : 0<a) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : Function.support h ⊆ Icc a b) {x : ℝ} (hx : 0<x) :
    KLCompactIsometry.synthesis h x = (2/Real.pi:ℂ) * ∫ u : ℝ,
      (Real.exp (-x*Real.cosh (2*Real.pi*u)) : ℂ) * (𝓕⁻ (spectralSchwartz h hh hc)) u := by
  rw [KLCompactIsometry.synthesis_eq_packet ha hs]
  change (2/Real.pi^2:ℂ)*KLPacketFubini.packet (spectralSchwartz h hh hc) x = _
  rw [packet_eq _ hx]
  field_simp

end DirichletWeylBound.KLPacketFourier
