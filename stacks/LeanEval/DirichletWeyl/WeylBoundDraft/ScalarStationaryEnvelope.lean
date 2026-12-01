module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FixedExponentialMultiplier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.ScalarStationaryEnvelope

lemma sqrt_product_lower {y : ℝ} (hy : 0≤y) :
    y≤Real.sqrt (1+y)*Real.sqrt y := by
  calc
    y = Real.sqrt y*Real.sqrt y := (Real.mul_self_sqrt hy).symm
    _ ≤ _ := by gcongr;linarith

lemma low_weight {P y : ℝ} (hP : 0≤P) (hy : 0≤y) :
    (1+P+y)^(-(5:ℝ))≤((1+P)⁻¹)/(1+y/(1+P))^4 := by
  rw [Real.rpow_neg (by positivity),Real.rpow_ofNat]
  have hp : 0<1+P := by positivity
  have hsum : 1+y/(1+P)=(1+P+y)/(1+P) := by field_simp
  rw [hsum,div_pow]
  apply (le_div_iff₀ (by positivity : 0<((1+P+y)^4/(1+P)^4))).mpr
  have he : ((1+P+y)^5)⁻¹*((1+P+y)^4/(1+P)^4)=1/((1+P+y)*(1+P)^4) := by field_simp
  rw [he]
  rw [inv_eq_one_div]
  apply one_div_le_one_div_of_le hp
  have hpow : 1≤(1+P)^4 := one_le_pow₀ (by linarith)
  nlinarith

/-- Combining the genuine scalar Mellin kernel with the true stationary square-root
saving yields the full 1/(1+abs P) coefficient, including lower spectral frequencies. -/
theorem exists_bound {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) {u₀ u₁ : ℝ} (hu : u₀<u₁)
    (hs : Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁)) :
    ∃C : ℝ,0<C ∧ ∀ f : ℝ → ℂ,∀ A B R P : ℝ,0≤A → 0≤B → 0≤R → 1≤|P| →
      (∀y,‖f y‖≤A*R) → (∀y,y≠0 → ‖f y‖≤B*R/Real.sqrt |y|) → ∀y : ℝ,
      ‖ShortExponentialMultiplier.kernel η P y*f y‖≤
        (C*(A+B)*R/(1+|P|))/(1+|y|/(1+|P|))^4 := by
  obtain ⟨C₀,hC₀,hb₀⟩ := FixedExponentialMultiplier.exists_envelope hη hu hs
  obtain ⟨C₁,hC₁,hb₁⟩ := FixedExponentialMultiplier.exists_lower_tail hη hu hs 5
  let C := C₁+C₀*(4/Real.exp u₀)
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro f A B R P hA hB hR hP hlen hstat y
  rw [norm_mul]
  by_cases hy : |y|≤Real.exp u₀*|P|/2
  · have hk := hb₁ P y hP hy
    have h := mul_le_mul hk (hlen y) (norm_nonneg _) (by positivity)
    apply h.trans
    have hw := low_weight (abs_nonneg P) (abs_nonneg y)
    calc
      _ ≤ C₁*(((1+|P|)⁻¹)/(1+|y|/(1+|P|))^4)*(A*R) := by
        gcongr
        simpa only [Nat.cast_ofNat] using hw
      _ ≤ _ := by
        have hc : C₁*A≤C*(A+B) := by
          have hd : 0≤C₀*(4/Real.exp u₀) := by positivity
          dsimp [C]
          nlinarith
        have hh := mul_le_mul_of_nonneg_right hc (show 0≤R/(1+|P|)/(1+|y|/(1+|P|))^4 by positivity)
        exact le_of_eq_of_le (by ring) (hh.trans_eq (by ring))
  · have hyp : 0 < |y| := lt_trans (by positivity) (lt_of_not_ge hy)
    have hyn : y≠0 := abs_pos.mp hyp
    have hd : 0<(1+|y|/(1+|P|))^4 := by positivity
    have h := mul_le_mul (hb₀ P y) (hstat y hyn) (norm_nonneg _) (by positivity)
    apply h.trans
    have hyP : (1+|P|)/(4/Real.exp u₀)≤|y| := by
      have hh := (lt_of_not_ge hy).le
      have he : (1+|P|)/(4/Real.exp u₀)=Real.exp u₀*(1+|P|)/4 := by field_simp
      rw [he]
      nlinarith [Real.exp_pos u₀]
    have hinv : 1/(Real.sqrt (1+|y|)*Real.sqrt |y|)≤(4/Real.exp u₀)/(1+|P|) := by
      have hsqrt := sqrt_product_lower (abs_nonneg y)
      apply (one_div_le_one_div_of_le hyp hsqrt).trans
      rw [div_le_div_iff₀ hyp (by positivity)]
      have hmul := (div_le_iff₀ (by positivity : 0<4/Real.exp u₀)).mp hyP
      nlinarith
    calc
      _ = (C₀*B*R)*(1/(Real.sqrt (1+|y|)*Real.sqrt |y|))/(1+|y|/(1+|P|))^4 := by ring
      _ ≤ (C₀*B*R)*((4/Real.exp u₀)/(1+|P|))/(1+|y|/(1+|P|))^4 := by gcongr
      _ ≤ _ := by
        have hc : C₀*B*(4/Real.exp u₀)≤C*(A+B) := by
          dsimp [C]
          have hd : 0≤C₀*(4/Real.exp u₀) := by positivity
          nlinarith
        have hh := mul_le_mul_of_nonneg_right hc (show 0≤R/(1+|P|)/(1+|y|/(1+|P|))^4 by positivity)
        exact le_of_eq_of_le (by ring) (hh.trans_eq (by ring))

end DirichletWeylBound.ScalarStationaryEnvelope
