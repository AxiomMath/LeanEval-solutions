module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMinusSpatialOscillatory
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortDyadicWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHyperbolic
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortMinusSpatialIdentity
open Complex MeasureTheory Set Filter CoupledPoissonWeight DyadicPoisson DyadicRescale NormalizedMinusEstimate
open TriplePhaseFourier AdmissibleShortMinusSpatialOscillatory
open scoped ContDiff Topology FourierTransform RealInnerProductSpace

def unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X : ℝ) (u : Space) : ℂ :=
  (profile u : ℂ)*AdmissibleShortTransform.transform χ true T Δ (Y₁*u 0) (Y₂*(u 1*u 2))
    (4*Real.pi*X*Real.sqrt (u 0*u 1*u 2))

lemma weight_scale {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
    (n : DyadicSeries.Scale) (u : Space) :
    AdmissibleShortDyadicWeight.weight χ T Δ d c n true (scale n u) =
      (Real.sqrt (volumeScale n) : ℂ)⁻¹ * unit χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c) u := by
  rw [AdmissibleShortDyadicWeight.weight_eq_actual]
  unfold AdmissibleShortPrimal.dyadicWeight
  change ((value n (scale n u)/Real.sqrt (scale n u 0*scale n u 1*scale n u 2):ℝ):ℂ)*
    AdmissibleShortTransform.transform χ true T Δ (firstVariable q (scale n u))
      (secondVariable q d (scale n u)) (besselArgument c (scale n u)) = _
  rw [firstVariable_scale,secondVariable_scale,besselArgument_scale]
  have h := normalized_cutoff_scale n u
  rw [NormalizedDyadicWeight.cutoff_value_eq] at h
  rw [h]
  simp only [unit,div_eq_mul_inv]
  push_cast
  ring

lemma fourier_scale {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n true) (frequency c m) =
      (Real.sqrt (volumeScale n) : ℂ) *
        𝓕 (unit χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c))
          (frequency 1 (fun i => m i*scales n i/c)) := by
  rw [DyadicFourierRescale.fourier_scale n]
  simp_rw [weight_scale]
  rw [show (fun u => (Real.sqrt (volumeScale n):ℂ)⁻¹ *
      unit χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c) u) =
    fun u => (Real.sqrt (volumeScale n):ℂ)⁻¹ •
      unit χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c) u by rfl,
    DyadicFourierRescale.fourier_const_smul]
  have hfreq : scale n (frequency c m) = frequency 1 (fun i => m i*scales n i/c) := by
    ext i
    change scales n i*(m i/c) = (m i*scales n i/c)/1
    ring
  rw [hfreq]
  have hs : (volumeScale n : ℂ) = (Real.sqrt (volumeScale n) : ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (volumeScale_pos n).le).symm
  have hn : (Real.sqrt (volumeScale n) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (volumeScale_pos n)).ne'
  rw [hs]
  simp only [smul_eq_mul]
  field_simp

lemma wave_pair {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X : ℝ)
    (m : Fin 3 → ℝ) (v : ℝ) (u : Space) :
    wave χ T Δ Y₁ Y₂ 1 X m v u + wave χ T Δ Y₁ Y₂ (-1) X m v u =
      2*Complex.exp (-2*Real.pi*I*(inner ℝ u (frequency 1 m):ℝ))*
        ((Real.cos (4*Real.pi*X*Real.sqrt (u 0*u 1*u 2)*Real.sinh v):ℝ):ℂ)*
          AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v u := by
  have hi : inner ℝ u (frequency 1 m) = ∑ i : Fin 3, m i*u i := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,frequency,div_one]
  rw [hi,Complex.ofReal_cos,Complex.cos]
  simp only [wave,TriplePhaseGeometry.phase,TriplePhaseGeometry.height]
  push_cast
  ring_nf
  simp only [sub_eq_add_neg,Complex.exp_add]
  ring

lemma fourier_unit {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ X : ℝ}
    (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X)
    (m : Fin 3 → ℝ) :
    𝓕 (unit χ T Δ Y₁ Y₂ X) (frequency 1 m) = (Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)*
      ∫ v : ℝ, TriplePhaseIntegral.integral 1 (X*Real.sinh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) +
        TriplePhaseIntegral.integral (-1) (X*Real.sinh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) := by
  rw [← integral_swap χ hΔ hDT hY₁ hY₂ X m,← integral_const_mul,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [smul_eq_mul]
  by_cases hu : profile u = 0
  · simp only [unit,hu,Complex.ofReal_zero,zero_mul,wave,AdmissibleShortSpatialAmplitude.amplitude,mul_zero,add_zero,integral_zero]
  · have hp := RescaledMinusJets.profile_support hu
    have hu0 : 0 < u 0 := by have := (hp 0).1; linarith
    have hu1 : 0 < u 1 := by have := (hp 1).1; linarith
    have hu2 : 0 < u 2 := by have := (hp 2).1; linarith
    have h₁ := mul_pos hY₁ hu0
    have h₂ := mul_pos hY₂ (mul_pos hu1 hu2)
    have hx : 0 < 4*Real.pi*X*Real.sqrt (u 0*u 1*u 2) := by positivity
    simp_rw [wave_pair,AdmissibleShortSpatialAmplitude.amplitude_eq]
    rw [unit,AdmissibleShortHyperbolic.minus_full χ hΔ hDT h₁ h₂ hx]
    simp_rw [show (fun v => 2*Complex.exp (-2*Real.pi*I*(inner ℝ u (frequency 1 m):ℝ))*
        (Real.cos (4*Real.pi*X*Real.sqrt (u 0*u 1*u 2)*Real.sinh v):ℂ)*
          ((profile u:ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ (Y₁*u 0) (Y₂*(u 1*u 2)) v)) =
      fun v => (2*Complex.exp (-2*Real.pi*I*(inner ℝ u (frequency 1 m):ℝ))*(profile u:ℂ))*
        ((Real.cos (4*Real.pi*X*Real.sqrt (u 0*u 1*u 2)*Real.sinh v):ℂ)*
          AdmissibleShortCoshAmplitude.amplitude χ T Δ (Y₁*u 0) (Y₂*(u 1*u 2)) v) by funext v; ring]
    rw [integral_const_mul]
    push_cast
    ring_nf

end DirichletWeylBound.AdmissibleShortMinusSpatialIdentity
