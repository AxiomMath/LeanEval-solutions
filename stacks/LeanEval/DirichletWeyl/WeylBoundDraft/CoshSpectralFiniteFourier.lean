module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralFinitePhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set MeasureTheory
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.CoshSpectralFiniteFourier
open CoupledPoissonWeight CoshSpectralFinitePhysical TriplePhaseFourier

lemma signedAmplitude_support (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
    (n : DyadicSeries.Scale) : Function.support (signedAmplitude R χ T d c s n) ⊆
      ProductMellin.box (fun i => DyadicPoisson.scales n i/2) (fun i => 2*DyadicPoisson.scales n i) := by
  intro x hx
  have hc : (NormalizedDyadicWeight.cutoff n).value x≠0 :=
    fun hz => hx (signedAmplitude_zero R χ T d c s n hz)
  exact DyadicPoisson.value_support n ((mul_ne_zero_iff.mp hc).1)

lemma continuous_main (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 1≤T) (hd : 0<d) (hc : 0<c) (n : DyadicSeries.Scale) :
    Continuous (ActualSpectralPhysical.main R χ T d c n) := by
  rw [show ActualSpectralPhysical.main R χ T d c n=fun x =>
    oscillatoryMain 1 c (signedAmplitude R χ T d c 1 n) x+
    oscillatoryMain (-1) c (signedAmplitude R χ T d c (-1) n) x from funext (main_eq R χ T d hc n)]
  exact (TriplePhaseCoshMain.continuous_oscillatoryMain _ _ (contDiff_signedAmplitude R χ hT hd c 1 n).continuous).add
    (TriplePhaseCoshMain.continuous_oscillatoryMain _ _ (contDiff_signedAmplitude R χ hT hd c (-1) n).continuous)

lemma compact_main (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale) :
    HasCompactSupport (ActualSpectralPhysical.main R χ T d c n) :=
  (NormalizedDyadicWeight.cutoff n).compact.comp_left (by simp : ((0 : ℝ) : ℂ)=0) |>.mul_right |>.mul_right

lemma integrable_signedAmplitude (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d : ℝ} (hT : 1≤T) (hd : 0<d) (c s : ℝ) (n : DyadicSeries.Scale) :
    Integrable (signedAmplitude R χ T d c s n) :=
  (contDiff_signedAmplitude R χ hT hd c s n).continuous.integrable_of_hasCompactSupport
    (compact_signedAmplitude R χ T d c s n)

lemma integrable_remainder (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d c : ℝ} (hT : 1≤T) (hd : 0<d) (hc : 0<c) (n : DyadicSeries.Scale) :
    Integrable (ActualSpectralPhysical.remainder R χ T d c n) :=
  (NormalizedDyadicWeight.plusSchwartz χ (by linarith) hd hc n).integrable.sub
    ((continuous_main R χ hT hd hc n).integrable_of_hasCompactSupport (compact_main R χ T d c n))

/-- Exact Fourier decomposition of the original normalized plus transform with all finite spectral terms. -/
theorem fourier_decomposition (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T d c : ℝ} (hT : 1≤T) (hd : 0<d) (hc : 0<c) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    𝓕 (NormalizedDyadicWeight.plus χ T d c n) (frequency c m)=
      TriplePhaseIntegral.integral 1 1 c m (signedAmplitude R χ T d c 1 n)+
      TriplePhaseIntegral.integral (-1) 1 c m (signedAmplitude R χ T d c (-1) n)+
      𝓕 (ActualSpectralPhysical.remainder R χ T d c n) (frequency c m) := by
  have he := TriplePhaseFourierBounds.fourier_sub (NormalizedDyadicWeight.plusSchwartz χ (by linarith) hd hc n).continuous
    (continuous_main R χ hT hd hc n)
    (CompactCoupledWeight.hasCompactSupport_integrated _ χ T d c plusKernel) (compact_main R χ T d c n) (frequency c m)
  have hm := TriplePhaseFourierBounds.fourier_add
    (TriplePhaseCoshMain.continuous_oscillatoryMain 1 c (contDiff_signedAmplitude R χ hT hd c 1 n).continuous)
    (TriplePhaseCoshMain.continuous_oscillatoryMain (-1) c (contDiff_signedAmplitude R χ hT hd c (-1) n).continuous)
    (compact_signedAmplitude R χ T d c 1 n).mul_left (compact_signedAmplitude R χ T d c (-1) n).mul_left (frequency c m)
  have hid : ActualSpectralPhysical.main R χ T d c n=fun x =>
      oscillatoryMain 1 c (signedAmplitude R χ T d c 1 n) x+
      oscillatoryMain (-1) c (signedAmplitude R χ T d c (-1) n) x := funext (main_eq R χ T d hc n)
  change 𝓕 (ActualSpectralPhysical.remainder R χ T d c n) (frequency c m)=_ at he
  rw [hid,hm,fourier_eq_integral,fourier_eq_integral] at he
  change 𝓕 (ActualSpectralPhysical.remainder R χ T d c n) (frequency c m)=
    𝓕 (NormalizedDyadicWeight.plus χ T d c n) (frequency c m)-_ at he
  linear_combination -he

end DirichletWeylBound.CoshSpectralFiniteFourier
