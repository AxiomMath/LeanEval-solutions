module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LowMinusDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeightFullDerivative
public import LeanEval.DirichletWeyl.WeylBoundDraft.DiagonalMoment

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CoupledMinusDecay

open Complex MeasureTheory Set Filter LowMinusDecay
open scoped Topology ContDiff

/-- The actual shared-t GL2 factors stay inside the minus spectral integral. -/
noncomputable def integrand {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T y₁ y₂ x t : ℝ) : ℂ :=
  MinusBesselTransform.integrand (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x t *
    GL2AFEWeight.weight χ 1 t y₁ * GL2AFEWeight.weight χ 2 t y₂

/-- The full-real spectral integral occurring in the coupled Eq4.6 weight, before the cutoff. -/
noncomputable def transform {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ) : ℂ :=
  ∫ t : ℝ, integrand χ T y₁ y₂ x t

lemma low_integrand_neg (T x t : ℝ) :
    MinusBesselTransform.integrand (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x (-t) =
      MinusBesselTransform.integrand (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x t := by
  simp only [MinusBesselTransform.integrand, mul_neg, Complex.ofReal_neg,
    BesselK.K_neg_order, Real.sinh_neg, SpectralTest.lowTest_even]
  ring

lemma norm_low_integrand_decay_abs_le (n : ℕ) {T x : ℝ} (hT : 1 ≤ T) (hx : 0 < x) (t : ℝ) :
    ‖MinusBesselTransform.integrand (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x t‖ ≤
      (kernelDecayConstant x * decayTradeConstant n / (1 + x / T)^n) * scaledLowMomentIntegrand T n t := by
  rcases le_total 0 t with ht | ht
  · exact norm_low_integrand_decay_le n hT hx ht
  · have h := norm_low_integrand_decay_le n hT hx (neg_nonneg.mpr ht)
    simpa only [low_integrand_neg, scaledLowMomentIntegrand, abs_neg,
      Complex.ofReal_neg, SpectralTest.lowTest_even] using h

/-- Every normalized GL2 y derivative has a constant independent of q, character, t, and positive y. -/
theorem exists_normalized_weight_bound (j : ℕ) (hj : 1 ≤ j) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y →
      y^k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) y‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := GL2AFEWeightFullDerivative.exists_iteratedDeriv_full_decay j hj k 1 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro q χ t y hy
  apply (hb q χ t y hy).trans
  have hr : (1 + y / (1 + |t|)^j)^(-(1 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by norm_num)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hr hC.le

lemma measurable_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ)
    {y₁ y₂ x : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    Measurable (integrand χ T y₁ y₂ x) := by
  exact (((MinusBesselTransform.continuous_integrand _
    (MinusBesselTransform.continuous_lowTest_real T) hx).measurable.mul
    (DiagonalMoment.measurable_weight χ 1 hy₁)).mul (DiagonalMoment.measurable_weight χ 2 hy₂))

/-- A uniform majorant for the actual coupled integrand, with no assumed weight bound. -/
theorem exists_integrand_decay_bound : ∃ W : ℝ, 0 < W ∧ ∀ (q : ℕ)
    (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ) (n : ℕ),
    1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x → ∀ t : ℝ,
      ‖integrand χ T y₁ y₂ x t‖ ≤
        (W * kernelDecayConstant x * decayTradeConstant n / (1 + x / T)^n) * scaledLowMomentIntegrand T n t := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_normalized_weight_bound 1 (by norm_num) 0
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_normalized_weight_bound 2 (by norm_num) 0
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  intro q χ T y₁ y₂ x n hT hy₁ hy₂ hx t
  have h₁ : ‖GL2AFEWeight.weight χ 1 t y₁‖ ≤ C₁ := by simpa using hb₁ q χ t y₁ hy₁
  have h₂ : ‖GL2AFEWeight.weight χ 2 t y₂‖ ≤ C₂ := by simpa using hb₂ q χ t y₂ hy₂
  rw [integrand, norm_mul, norm_mul]
  have hb := norm_low_integrand_decay_abs_le n hT hx t
  have hmajor0 := (norm_nonneg _).trans hb
  calc
    _ ≤ ((kernelDecayConstant x * decayTradeConstant n / (1 + x / T)^n) * scaledLowMomentIntegrand T n t) * C₁ * C₂ := by
      gcongr
    _ = _ := by ring

/-- Absolute convergence of the genuine full-real coupled integral. -/
theorem integrable_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ x : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    Integrable (integrand χ T y₁ y₂ x) := by
  obtain ⟨W, hW, hb⟩ := exists_integrand_decay_bound
  exact ((integrable_scaledLowMomentIntegrand hT 0).const_mul
    (W * kernelDecayConstant x * decayTradeConstant 0 / (1 + x / T)^0)).mono'
    (measurable_integrand χ T hy₁ hy₂ hx).aestronglyMeasurable
    (Eventually.of_forall (hb q χ T y₁ y₂ x 0 hT hy₁ hy₂ hx))

/-- The actual coupled transform has arbitrary spatial decay, uniformly in both positive GL2 variables. -/
theorem exists_transform_decay_nat (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ)
    (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
    1 ≤ T → 0 < y₁ → 0 < y₂ → 1 ≤ x →
      ‖transform χ T y₁ y₂ x‖ ≤ C * T^3 * (1 + x / T)^(-(n : ℝ)) := by
  obtain ⟨W, hW, hb⟩ := exists_integrand_decay_bound
  let C : ℝ := W * kernelDecayConstant 1 * decayTradeConstant n * lowMomentConstant n
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (mul_pos hW (kernelDecayConstant_pos (by norm_num)))
      (decayTradeConstant_pos n)) (lowMomentConstant_pos n)
  refine ⟨C, hC, ?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hK := (kernelDecayConstant_pos hx0).le
  have hD := (decayTradeConstant_pos n).le
  have hi := integrable_scaledLowMomentIntegrand hT n
  have hbound := norm_integral_le_of_norm_le
    (hi.const_mul (W * kernelDecayConstant x * decayTradeConstant n / (1 + x / T)^n))
    (Eventually.of_forall (hb q χ T y₁ y₂ x n hT hy₁ hy₂ hx0))
  rw [integral_const_mul] at hbound
  rw [transform, Real.rpow_neg (by positivity : 0 ≤ 1 + x / T), Real.rpow_natCast, ← div_eq_mul_inv]
  calc
    _ ≤ (W * kernelDecayConstant x * decayTradeConstant n / (1 + x / T)^n) *
        (lowMomentConstant n * T^3) := hbound.trans (mul_le_mul_of_nonneg_left
          (integral_scaledLowMoment_le hT n) (by positivity))
    _ ≤ (W * kernelDecayConstant 1 * decayTradeConstant n / (1 + x / T)^n) *
        (lowMomentConstant n * T^3) := by
      have hM := (lowMomentConstant_pos n).le
      gcongr
      exact kernelDecayConstant_le_one hx
    _ = _ := by dsimp [C]; ring

theorem exists_transform_decay (A : ℝ) (_hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ)
    (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
    1 ≤ T → 0 < y₁ → 0 < y₂ → 1 ≤ x →
      ‖transform χ T y₁ y₂ x‖ ≤ C * T^3 * (1 + x / T)^(-A) := by
  obtain ⟨n, hn⟩ := exists_nat_ge A
  obtain ⟨C, hC, hb⟩ := exists_transform_decay_nat n
  refine ⟨C, hC, ?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  exact (hb q χ T y₁ y₂ x hT hy₁ hy₂ hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (div_nonneg hx0.le hT0.le)) (by linarith)) (by positivity))

end DirichletWeylBound.CoupledMinusDecay
