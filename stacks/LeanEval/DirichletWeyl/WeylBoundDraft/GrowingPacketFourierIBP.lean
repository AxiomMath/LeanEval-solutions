module
import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GrowingPacketFourierIBP
open Complex MeasureTheory Set Filter
open scoped FourierTransform ContDiff

/-- The Fourier integral with the original packet's phase convention. -/
def integral (f : ℝ → ℂ) (a : ℝ) : ℂ :=
  ∫ u : ℝ, f u * Complex.exp (-2*I*(a : ℂ)*(u : ℂ))

lemma integral_eq_fourier (f : ℝ → ℂ) (a : ℝ) :
    integral f a = 𝓕 f (a/Real.pi) := by
  rw [integral,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [RCLike.inner_apply',conj_trivial,smul_eq_mul]
  have he : ((-2*Real.pi*(u*(a/Real.pi)) : ℝ) : ℂ)*I = -2*I*(a : ℂ)*(u : ℂ) := by
    push_cast
    field_simp
  rw [he]
  ring

lemma norm_integral_le (f : ℝ → ℂ) (a : ℝ) : ‖integral f a‖ ≤ ∫ u : ℝ, ‖f u‖ := by
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [] with u
  have he : ‖Complex.exp (-2*I*(a : ℂ)*(u : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [norm_mul,he,mul_one]

/-- Global integration by parts; every derivative is the actual derivative of f. -/
lemma integral_iteratedDeriv (f : ℝ → ℂ) (n : ℕ) (hf : ContDiff ℝ ∞ f)
    (hi : ∀ m : ℕ, Integrable (iteratedDeriv m f)) (a : ℝ) :
    integral (iteratedDeriv n f) a = (2*I*(a : ℂ))^n * integral f a := by
  rw [integral_eq_fourier,integral_eq_fourier]
  have h := congrFun (Real.fourier_iteratedDeriv hf (fun m _ => hi m) (show (n : ℕ∞) ≤ ⊤ from le_top)) (a/Real.pi)
  have he : 2*(Real.pi : ℂ)*I*((a/Real.pi : ℝ) : ℂ) = 2*I*(a : ℂ) := by
    push_cast
    field_simp
  simpa only [smul_eq_mul,he] using h

lemma frequency_power_mul_norm_le (f : ℝ → ℂ) (n : ℕ) (hf : ContDiff ℝ ∞ f)
    (hi : ∀ m : ℕ, Integrable (iteratedDeriv m f)) (a : ℝ) :
    |a|^n*‖integral f a‖ ≤ ∫ u : ℝ, ‖iteratedDeriv n f u‖ := by
  have h := norm_integral_le (iteratedDeriv n f) a
  rw [integral_iteratedDeriv f n hf hi a,norm_mul,norm_pow] at h
  simp only [norm_mul,norm_I,Complex.norm_ofNat,mul_one,Complex.norm_real,Real.norm_eq_abs] at h
  apply le_trans _ h
  gcongr
  nlinarith [abs_nonneg a]

/-- Zeroth and nth derivative masses give decay at the packet's actual scaled frequency. -/
lemma norm_integral_le_of_masses (f : ℝ → ℂ) (n : ℕ) (hf : ContDiff ℝ ∞ f)
    (hi : ∀ m : ℕ, Integrable (iteratedDeriv m f)) {A : ℝ} (hA : 0 ≤ A)
    (hzero : (∫ u : ℝ, ‖f u‖) ≤ A) (hn : (∫ u : ℝ, ‖iteratedDeriv n f u‖) ≤ A) (a : ℝ) :
    ‖integral f a‖ ≤ 2^n*A/(1+|a|)^n := by
  apply (le_div_iff₀ (by positivity : 0 < (1+|a|)^n)).mpr
  have h0 := (norm_integral_le f a).trans hzero
  have hp := (frequency_power_mul_norm_le f n hf hi a).trans hn
  by_cases ha : |a| ≤ 1
  · calc
      _ ≤ A*2^n := mul_le_mul h0 (by gcongr; linarith) (by positivity) hA
      _ = _ := by ring
  · have hh : 1 ≤ |a| := le_of_lt (lt_of_not_ge ha)
    calc
      _ ≤ ‖integral f a‖*(2*|a|)^n := by gcongr; linarith
      _ = 2^n*(|a|^n*‖integral f a‖) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

end DirichletWeylBound.GrowingPacketFourierIBP
