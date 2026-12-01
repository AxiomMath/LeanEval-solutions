module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseLowerTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.ShortExponentialMultiplier
open CubicPhaseMellin OneDimensionalMellin ExponentialPhaseMellin

/-- The genuine scalar Mellin multiplier, with the inverse normalization and positive synthesis sign. -/
def kernel (η : ℝ → ℂ) (P y : ℝ) : ℂ :=
  (2*Real.pi : ℂ)⁻¹ * spectrum (phaseProfile η P) (-y)

lemma norm_kernel (η : ℝ → ℂ) (P y : ℝ) :
    ‖kernel η P y‖ = (2*Real.pi)⁻¹ * ‖spectrum (phaseProfile η P) (-y)‖ := by
  rw [kernel,norm_mul,norm_inv]
  congr 1
  norm_cast
  rw [Real.norm_eq_abs,abs_of_pos (by positivity)]

lemma integrable_kernel {η : ℝ → ℂ} {a b : ℝ} (hη : ContDiff ℝ ∞ η)
    (ha : 0<a) (hs : Function.support η ⊆ Icc a b) (P : ℝ) :
    Integrable (kernel η P) := by
  exact ((integrable_spectrum (contDiff_phaseProfile hη P) ha
    ((support_phaseProfile η P).trans hs)).comp_neg).const_mul _

/-- Exact Mellin inversion with frequency y and phase +y log z. -/
theorem inversion {η : ℝ → ℂ} {a b z : ℝ} (hη : ContDiff ℝ ∞ η)
    (ha : 0<a) (hs : Function.support η ⊆ Icc a b) (hz : 0<z) (P : ℝ) :
    phaseProfile η P z = ∫ y : ℝ, Complex.exp (((y*Real.log z:ℝ):ℂ)*I)*kernel η P y := by
  rw [OneDimensionalMellin.inversion (contDiff_phaseProfile hη P) ha
    ((support_phaseProfile η P).trans hs) hz]
  rw [← integral_neg_eq_self (fun y : ℝ => Complex.exp (-(y*Real.log z:ℝ)*I)*
    spectrum (phaseProfile η P) y),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [neg_mul,Complex.ofReal_neg,neg_neg,kernel]
  ring

/-- Actual signed multiplier envelope, with true cutoff derivatives retained. -/
theorem exists_envelope {u₀ u₁ : ℝ} (hu : u₀<u₁) : ∃ C : ℝ, 0<C ∧
    ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η →
    Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁) →
    ∀ P y B : ℝ, 0≤B →
      (∀ j≤5, ∀ u∈Icc u₀ u₁, ‖iteratedDeriv j (logAmplitude η) u‖≤B) →
      ‖kernel η P y‖ ≤ (C*B/Real.sqrt (1+|y|))/(1+|y|/(1+|P|))^4 := by
  obtain ⟨C,hC,hb⟩ := exists_signed_spectrum_envelope hu
  refine ⟨(2*Real.pi)⁻¹*C,by positivity,?_⟩
  intro η hη hs P y B hB hjet
  rw [norm_kernel]
  have h := mul_le_mul_of_nonneg_left (hb η hη hs P y B hB hjet)
    (show 0≤(2*Real.pi)⁻¹ by positivity)
  rw [← Real.sqrt_eq_rpow] at h
  refine h.trans_eq ?_; ring

/-- Uniform square-root decay including every signed phase scale. -/
theorem exists_sqrt_bound {u₀ u₁ : ℝ} (hu : u₀<u₁) : ∃ C : ℝ, 0<C ∧
    ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η →
    Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁) →
    ∀ P y B : ℝ, 0≤B →
      (∀ j≤5, ∀ u∈Icc u₀ u₁, ‖iteratedDeriv j (logAmplitude η) u‖≤B) →
      ‖kernel η P y‖ ≤ C*B/Real.sqrt (1+|y|) := by
  obtain ⟨C,hC,hb⟩ := exists_envelope hu
  refine ⟨C,hC,?_⟩
  intro η hη hs P y B hB hjet
  apply (hb η hη hs P y B hB hjet).trans
  apply div_le_self (by positivity)
  exact one_le_pow₀ (by
    have : 0≤|y|/(1+|P|) := by positivity
    linarith)

/-- The normalized true multiplier has arbitrary lower tails, without spectral compact support. -/
theorem exists_lower_tail (N : ℕ) {u₀ u₁ : ℝ} (hu : u₀<u₁) : ∃ C : ℝ, 0<C ∧
    ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η →
    Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁) →
    ∀ P y B : ℝ, 1≤|P| →0≤B →
      (∀ j≤N, ∀ u∈Icc u₀ u₁, ‖iteratedDeriv j (logAmplitude η) u‖≤B) →
      |y|≤Real.exp u₀*|P|/2 →
      ‖kernel η P y‖ ≤ C*B*(1+|P|+|y|)^(-(N:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := ExponentialPhaseLowerTail.exists_signed_lower_bound N hu
  refine ⟨(2*Real.pi)⁻¹*C,by positivity,?_⟩
  intro η hη hs P y B hP hB hjet hy
  rw [norm_kernel,spectrum_eq_F]
  have h := mul_le_mul_of_nonneg_left
    (hb _ (contDiff_logAmplitude hη) (support_logAmplitude hs) P y B hP hB hjet hy)
    (show 0≤(2*Real.pi)⁻¹ by positivity)
  refine h.trans_eq ?_; ring

end DirichletWeylBound.ShortExponentialMultiplier
