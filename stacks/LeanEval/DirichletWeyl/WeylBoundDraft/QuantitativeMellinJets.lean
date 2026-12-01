module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuantitativeMellinJets
open Complex Real MeasureTheory Set ProductMellin
open scoped ContDiff FourierTransform

/-- A finite list of actual L1 derivative bounds gives an explicit radial Fourier bound. -/
theorem fourier_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ j ≤ N, (∫ x, ‖iteratedFDeriv ℝ j f x‖) ≤ B) (ξ : V) :
    (1+‖ξ‖)^N*‖𝓕 f ξ‖ ≤ 4^N*(N+1 : ℕ)*B := by
  let g : SchwartzMap V ℂ := hs.toSchwartzMap hf
  have hpow (k : ℕ) (hk : k ≤ N) : ‖ξ‖^k*‖𝓕 f ξ‖ ≤ 2^N*(N+1 : ℕ)*B := by
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := ⊤) hf
      (fun i j _ _ => g.integrable_pow_mul_iteratedFDeriv (μ := volume) i j)
      (k := 0) (n := k) (by simp) (by simp) ξ
    simp only [norm_iteratedFDeriv_zero,pow_zero,one_mul,Nat.cast_zero,mul_zero,zero_add,
      Finset.range_one,Finset.singleton_product,Finset.sum_map,Function.Embedding.sectR_apply] at h
    calc
      _ ≤ 2^k*∑ j ∈ Finset.range (k+1), ∫ x, ‖iteratedFDeriv ℝ j f x‖ := by
        convert h using 1
        rfl
      _ ≤ 2^k*∑ _j ∈ Finset.range (k+1), B := by
        gcongr with j hj
        exact hb j (by have := Finset.mem_range.mp hj; omega)
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        rw [← mul_assoc]
        gcongr
        norm_num
  have hfour : (2 : ℝ)^N*2^N = 4^N := by rw [← mul_pow]; norm_num
  by_cases hξ : ‖ξ‖ ≤ 1
  · have h0 : ‖𝓕 f ξ‖ ≤ 2^N*(N+1 : ℕ)*B := by simpa using hpow 0 (Nat.zero_le N)
    calc
      _ ≤ 2^N*‖𝓕 f ξ‖ := by gcongr; linarith
      _ ≤ 2^N*(2^N*(N+1 : ℕ)*B) := mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = _ := by rw [← mul_assoc,← mul_assoc,hfour]
  · have hξ' : 1 ≤ ‖ξ‖ := le_of_lt (lt_of_not_ge hξ)
    calc
      _ ≤ (2*‖ξ‖)^N*‖𝓕 f ξ‖ := by gcongr; linarith
      _ = 2^N*(‖ξ‖^N*‖𝓕 f ξ‖) := by rw [mul_pow,mul_assoc]
      _ ≤ 2^N*(2^N*(N+1 : ℕ)*B) := mul_le_mul_of_nonneg_left (hpow N le_rfl) (by positivity)
      _ = _ := by rw [← mul_assoc,← mul_assoc,hfour]

/-- An explicit finite logarithmic-jet seminorm for the true vertical Mellin integral. -/
theorem vertical_bound {d : ℕ} {f : Space d → ℂ} {a b : Fin d → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (σ : Fin d → ℝ) (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ j ≤ N, (∫ u : Space d, ‖iteratedFDeriv ℝ j (logPullback f σ) u‖) ≤ B)
    (t : Space d) :
    (1+‖t‖)^N*‖verticalSpectrum f σ t‖ ≤
      (1+2*π)^N*4^N*(N+1 : ℕ)*B := by
  have hF := fourier_bound (contDiff_logPullback hf σ) (hasCompactSupport_logPullback ha hs σ)
    N hB hb ((2*π)⁻¹ • t)
  have he : ‖t‖ = (2*π)*‖(2*π)⁻¹ • t‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<(2*π)⁻¹)]
    field_simp
  have hnorm : 1+‖t‖ ≤ (1+2*π)*(1+‖(2*π)⁻¹ • t‖) := by
    rw [he]
    nlinarith [norm_nonneg ((2*π)⁻¹ • t),Real.pi_pos]
  rw [verticalSpectrum_eq,spectrum_eq_fourier]
  calc
    _ ≤ ((1+2*π)*(1+‖(2*π)⁻¹ • t‖))^N*‖𝓕 (logPullback f σ) ((2*π)⁻¹ • t)‖ := by gcongr
    _ = (1+2*π)^N*((1+‖(2*π)⁻¹ • t‖)^N*‖𝓕 (logPullback f σ) ((2*π)⁻¹ • t)‖) := by rw [mul_pow,mul_assoc]
    _ ≤ (1+2*π)^N*(4^N*(N+1 : ℕ)*B) := mul_le_mul_of_nonneg_left hF (by positivity)
    _ = _ := by ring

end DirichletWeylBound.QuantitativeMellinJets
