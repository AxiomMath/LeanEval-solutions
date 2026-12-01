module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledSmallMinusFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllMinusFourier

open Complex MeasureTheory Set CoupledPoissonWeight NormalizedMinusEstimate
open scoped FourierTransform

/-- The proved amplitudes, with the interior loss restricted to the small range. -/
def amplitude (δ A T X : ℝ) : ℝ :=
  if X < 1 then X^(1-2*δ)*T^(1+2*δ) else T^3*(1+X/T)^(-A)

/-- The two proved Fourier scales; no stronger stationary-phase scale is assumed. -/
def frequencyScale (T X : ℝ) : ℝ := if X < 1 then T+X else 1+X*T

lemma amplitude_nonneg (δ A T : ℝ) {X : ℝ} (hX : 0 < X) (hT : 1 ≤ T) :
    0 ≤ amplitude δ A T X := by
  have hT0 : 0 < T := by linarith
  unfold amplitude
  split_ifs <;> positivity

lemma frequencyScale_pos {T X : ℝ} (hT : 1 ≤ T) (hX : 0 < X) : 0 < frequencyScale T X := by
  have hT0 : 0 < T := by linarith
  unfold frequencyScale
  split_ifs <;> positivity

/-- Actual normalized minus Fourier estimate for every positive argument scale. -/
theorem exists_normalized_minus_fourier_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 0 < d → 0 < c → ∀ ξ : Space,
      ‖𝓕 (NormalizedDyadicWeight.minus χ T d c n) ξ‖ ≤
        C*Real.sqrt (volumeScale n)*amplitude δ A T (argumentScale n c)*
          (1+‖DyadicRescale.scale n ξ‖/frequencyScale T (argumentScale n c))^(-B) := by
  obtain ⟨C₁,hC₁,hb₁⟩ := RescaledSmallMinusFourier.exists_normalized_minus_fourier_bound hδ hδ' B hB
  obtain ⟨C₂,hC₂,hb₂⟩ := RescaledMinusFourier.exists_normalized_minus_fourier_bound A hA B hB
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro q _ χ T d c n hT hd hc ξ
  have hT0 : 0 < T := by linarith
  have hX : 0 < argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
  by_cases hs : argumentScale n c < 1
  · simp only [amplitude,frequencyScale,ite_true,hs]
    apply (hb₁ q χ T d c n hT hd hc hs ξ).trans
    have h : C₁ ≤ C₁+C₂ := by linarith
    calc
      _ ≤ (C₁+C₂)*Real.sqrt (volumeScale n)*(argumentScale n c)^(1-2*δ)*T^(1+2*δ)*
          (1+‖DyadicRescale.scale n ξ‖/(T+argumentScale n c))^(-B) := by gcongr
      _ = _ := by ring
  · simp only [amplitude,frequencyScale,ite_false,hs]
    apply (hb₂ q χ T d c n hT hd hc (le_of_not_gt hs) ξ).trans
    have h : C₂ ≤ C₁+C₂ := by linarith
    calc
      _ ≤ (C₁+C₂)*Real.sqrt (volumeScale n)*T^3*(1+argumentScale n c/T)^(-A)*
          (1+‖DyadicRescale.scale n ξ‖/(1+argumentScale n c*T))^(-B) := by gcongr
      _ = _ := by ring

/-- Product-coordinate decay with the correct branch-specific frequency scale. -/
theorem exists_normalized_minus_product_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 0 < d → 0 < c → ∀ ξ : Space,
      ‖𝓕 (NormalizedDyadicWeight.minus χ T d c n) ξ‖ ≤
        C*Real.sqrt (volumeScale n)*amplitude δ A T (argumentScale n c)*
          ∏ i : Fin 3, (1+DyadicPoisson.scales n i*|ξ i|/frequencyScale T (argumentScale n c))^(-B) := by
  obtain ⟨C,hC,hb⟩ := exists_normalized_minus_fourier_bound hδ hδ' A (3*B) hA (by positivity)
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c n hT hd hc ξ
  have hX : 0 < argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
  apply (hb q χ T d c n hT hd hc ξ).trans
  have he := RescaledMinusFourier.joint_decay_le_product (DyadicRescale.scale n ξ) (frequencyScale_pos hT hX) hB
  have hp : (∏ i : Fin 3, (1+|(DyadicRescale.scale n ξ) i|/frequencyScale T (argumentScale n c))^(-B)) =
      ∏ i : Fin 3, (1+DyadicPoisson.scales n i*|ξ i|/frequencyScale T (argumentScale n c))^(-B) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [DyadicRescale.scale_apply,abs_mul,abs_of_pos (DyadicPoisson.scales_pos n i)]
  rw [hp] at he
  exact mul_le_mul_of_nonneg_left he (mul_nonneg (by positivity) (amplitude_nonneg δ A T hX hT))

theorem exists_normalized_minus_lattice_square_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 0 < d → 0 < c → ∀ m : Fin 3 → ℤ,
      ‖𝓕 (NormalizedDyadicWeight.minus χ T d c n) (MultidimensionalPoisson.latticePoint 3 c⁻¹ m)‖ ≤
        C*Real.sqrt (volumeScale n)*amplitude δ A T (argumentScale n c)*
          ∏ i : Fin 3, (1+(DyadicPoisson.scales n i/(c*frequencyScale T (argumentScale n c)))*|(m i : ℝ)|)⁻¹^2 := by
  obtain ⟨C,hC,hb⟩ := exists_normalized_minus_product_bound hδ hδ' A 2 hA (by norm_num)
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c n hT hd hc m
  have hX : 0 < argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
  have hP := frequencyScale_pos hT hX
  apply (hb q χ T d c n hT hd hc (MultidimensionalPoisson.latticePoint 3 c⁻¹ m)).trans_eq
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [MultidimensionalPoisson.latticePoint_apply,abs_mul,abs_inv,abs_of_pos hc]
  have he : DyadicPoisson.scales n i*(c⁻¹*|(m i : ℝ)|)/frequencyScale T (argumentScale n c) =
      (DyadicPoisson.scales n i/(c*frequencyScale T (argumentScale n c)))*|(m i : ℝ)| := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hN := DyadicPoisson.scales_pos n i
  rw [he,Real.rpow_neg (by positivity)]
  norm_num only [Real.rpow_ofNat]
  rw [inv_pow]

end DirichletWeylBound.AllMinusFourier
