module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSpectralPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseFourierBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSpectralFourierError
open Complex Real MeasureTheory Set CoupledPoissonWeight
open scoped FourierTransform

/-- The actual spectral residual vanishes outside the original dyadic spatial box. -/
theorem support_remainder (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) : Function.support (ActualSpectralPhysical.remainder R χ T d c n) ⊆ DyadicPoisson.supportBox n := by
  intro x hx
  have hv : DyadicPoisson.value n x≠0 := by
    intro hv
    apply hx
    apply ActualSpectralPhysical.remainder_zero
    rw [NormalizedDyadicWeight.cutoff_value_eq,hv,zero_div]
  exact DyadicPoisson.value_support n hv

/-- Fourier domination by a genuine integrable finite-box majorant. -/
theorem norm_fourier_le_box {f : Space → ℂ} (n : DyadicSeries.Scale)
    (hs : Function.support f ⊆ DyadicPoisson.supportBox n) {D : ℝ} (_hD : 0≤D)
    (hb : ∀ x, ‖f x‖≤D) (ξ : Space) :
    ‖𝓕 f ξ‖≤(27/8:ℝ)*NormalizedMinusEstimate.volumeScale n*D := by
  have hbox := DyadicPoisson.isCompact_supportBox n
  have hg : Integrable ((DyadicPoisson.supportBox n).indicator (fun _ : Space => D)) :=
    (integrableOn_const hbox.measure_lt_top.ne).integrable_indicator hbox.measurableSet
  rw [TriplePhaseFourierBounds.fourier_eq]
  apply (norm_integral_le_of_norm_le hg ?_).trans_eq
  · rw [integral_indicator hbox.measurableSet,setIntegral_const,smul_eq_mul]
    change (volume (DyadicPoisson.supportBox n)).toReal*D=_
    rw [NormalizedMinusFourier.volume_supportBox]
  · filter_upwards [] with x
    rw [norm_mul,TriplePhaseFourierBounds.norm_kernel,one_mul]
    by_cases hx : x∈DyadicPoisson.supportBox n
    · simpa only [Set.indicator_of_mem hx] using hb x
    · have hz : f x=0 := Function.notMem_support.mp (fun hf => hx (hs hf))
      simp only [Set.indicator_of_notMem hx,hz,norm_zero,le_refl]

/-- Arbitrary conductor saving for the Fourier transform of the true full-order spectral error.
The upper bound uses an explicit integrable majorant; exact Fourier splitting is a separate regularity obligation. -/
theorem exists_bound {κ B : ℝ} (hκ : 0<κ) :
    ∃ R : ℕ, ∃ K : ℝ, 0<K ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (T d c : ℝ) (n : DyadicSeries.Scale), 1≤T → 0<d → 0<c →
      T^2*(q:ℝ)^κ≤NormalizedMinusEstimate.argumentScale n c →
      ∀ ξ : Space, ‖𝓕 (ActualSpectralPhysical.remainder R χ T d c n) ξ‖≤
        K*Real.sqrt (NormalizedMinusEstimate.volumeScale n)*T^4*(q:ℝ)^(-B) := by
  obtain ⟨R,K,hK,hb⟩ := ActualSpectralPhysical.exists_pointwise_bound (B := B) hκ
  refine ⟨R,(27/8)*K,by positivity,?_⟩
  intro q _ χ T d c n hT hd hc hX ξ
  have hH := Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos n)
  apply (norm_fourier_le_box n (support_remainder R χ T d c n) (by positivity)
    (hb χ T d c n hT hd hc hX) ξ).trans_eq
  have hh := Real.sq_sqrt (NormalizedMinusEstimate.volumeScale_pos n).le
  field_simp
  rw [hh]

end DirichletWeylBound.ActualSpectralFourierError
