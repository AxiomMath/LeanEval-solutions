module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLocalizedBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusCoshMixedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform
namespace DirichletWeylBound.CoshLocalizedAmplitude
open CoshNormalForm CoshStationaryPhase CoshLocalizedBounds

def normalizedAmplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (T y₁ y₂ v : ℝ) : ℂ :=
  (y₁ : ℂ)^l * (y₂ : ℂ)^m * iteratedDeriv m (fun y₂ => iteratedDeriv l
    (fun y₁ => PlusCoshAmplitude.amplitude χ T y₁ y₂ v) y₁) y₂

lemma normalizedAmplitude_eq_jet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    normalizedAmplitude χ l m T y₁ y₂ = PlusCoshAmplitude.jet χ 0 l m T y₁ y₂ := by
  funext v
  exact PlusCoshMixedJets.normalized_mixed_deriv_eq χ 0 l m hT hy₁ hy₂ v

lemma normalizedAmplitude_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ v : ℝ) :
    normalizedAmplitude χ 0 0 T y₁ y₂ v = PlusCoshAmplitude.amplitude χ T y₁ y₂ v := by
  simp [normalizedAmplitude]

lemma contDiff_normalizedAmplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    ContDiff ℝ ∞ (normalizedAmplitude χ l m T y₁ y₂) := by
  rw [normalizedAmplitude_eq_jet χ l m hT hy₁ hy₂]
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _ v
  rw [PlusCoshAmplitude.iteratedDeriv_jet_v χ j l m hT hy₁ hy₂]
  exact (PlusCoshAmplitude.hasDerivAt_jet_v χ j l m hT hy₁ hy₂ v).differentiableAt

lemma exists_normalized_deriv_bound (l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → ∀ i ≤ 4, ∀ v,
        ‖iteratedFDeriv ℝ i (normalizedAmplitude χ l m T y₁ y₂) v‖ ≤ C * T ^ 4 := by
  choose c hc hb using (fun i => PlusCoshAmplitude.exists_jet_schwartz 0 i l m)
  let C : ℝ := ∑ i ∈ Finset.range 5, c i
  have hC : 0 < C := Finset.sum_pos (fun i _ => hc i) (by simp)
  refine ⟨C, hC, fun {q} χ T y₁ y₂ hT hy₁ hy₂ i hi v => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    normalizedAmplitude_eq_jet χ l m hT hy₁ hy₂,
    PlusCoshAmplitude.iteratedDeriv_jet_v χ i l m hT hy₁ hy₂]
  have hcC : c i ≤ C := Finset.single_le_sum (fun j _ => (hc j).le)
    (show i ∈ Finset.range 5 from Finset.mem_range.mpr (by omega))
  have h := hb i χ T y₁ y₂ v hT hy₁ hy₂
  simp only [pow_zero, div_one] at h
  exact h.trans (mul_le_mul hcC (pow_le_pow_right₀ hT hi) (by positivity) hC.le)

def actualSchwartz {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) : SchwartzMap ℝ ℂ :=
  localizedSchwartz (normalizedAmplitude χ l m T y₁ y₂)
    (contDiff_normalizedAmplitude χ l m hT hy₁ hy₂)

lemma actualSchwartz_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (u : ℝ) :
    actualSchwartz χ l m hT hy₁ hy₂ u =
      (cutoff (invCoord u) : ℂ) * normalizedAmplitude χ l m T y₁ y₂ (invCoord u) /
        (Real.sqrt (1 + u ^ 2 / 4) : ℂ) := by
  simp [actualSchwartz, localizedSchwartz_apply, localized, jacobian, div_eq_mul_inv]

lemma exists_actual_secondMoment_bound (l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ : ℝ}
      (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂),
        secondMoment (actualSchwartz χ l m hT hy₁ hy₂) ≤ C * T ^ 4 := by
  obtain ⟨A, hA, hAb⟩ := exists_localized_secondMoment_bound
  obtain ⟨B, hB, hBb⟩ := exists_normalized_deriv_bound l m
  refine ⟨A * B, mul_pos hA hB, fun {q} χ {T y₁ y₂} hT hy₁ hy₂ => ?_⟩
  apply (hAb _ (contDiff_normalizedAmplitude χ l m hT hy₁ hy₂) (B * T^4)
    (by positivity) (hBb χ T y₁ y₂ hT hy₁ hy₂)).trans_eq
  ring

def localizedIntegral {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (T y₁ y₂ x : ℝ) : ℂ := ∫ v : ℝ,
  (cutoff v : ℂ) * normalizedAmplitude χ l m T y₁ y₂ v * Complex.exp (I * x * Real.cosh v)

lemma localizedIntegral_normal_form {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (x : ℝ) :
    localizedIntegral χ l m T y₁ y₂ x = Complex.exp (I * x) *
      ∫ u : ℝ, actualSchwartz χ l m hT hy₁ hy₂ u * Complex.exp (I * x * u^2 / 2) :=
  integral_localized_phase _ x

lemma localizedIntegral_stationary_phase {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ x : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    localizedIntegral χ l m T y₁ y₂ x = Complex.exp (I*x) *
      ((Real.sqrt (2 * Real.pi / x) : ℂ) * Complex.exp (I * Real.pi / 4) *
        ∫ ξ : ℝ, (𝓕 (actualSchwartz χ l m hT hy₁ hy₂)) ξ * dualPhase x ξ) := by
  rw [localizedIntegral_normal_form χ l m hT hy₁ hy₂ x,
    stationary_phase (actualSchwartz χ l m hT hy₁ hy₂) hx]
  simp only [dualPhase_eq]

lemma exists_localized_remainder_bound (l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      ‖localizedIntegral χ l m T y₁ y₂ x -
        Complex.exp (I*x) * ((Real.sqrt (2 * Real.pi / x) : ℂ) *
          Complex.exp (I * Real.pi / 4) * normalizedAmplitude χ l m T y₁ y₂ 0)‖ ≤
            C * T ^ 4 * x ^ (-3 / 2 : ℝ) := by
  obtain ⟨B, hB, hb⟩ := exists_actual_secondMoment_bound l m
  let K : ℝ := Real.sqrt (2 * Real.pi) * (2 * Real.pi ^ 2)
  refine ⟨K * B, by dsimp [K]; positivity, fun {q} χ T y₁ y₂ x hT hy₁ hy₂ hx => ?_⟩
  rw [localizedIntegral_normal_form χ l m hT hy₁ hy₂ x, ← mul_sub, norm_mul,
    Complex.norm_exp_I_mul_ofReal, one_mul]
  have hz : actualSchwartz χ l m hT hy₁ hy₂ 0 = normalizedAmplitude χ l m T y₁ y₂ 0 :=
    localized_zero _
  rw [← hz]
  apply (stationary_remainder_rpow (actualSchwartz χ l m hT hy₁ hy₂) hx).trans
  calc
    _ ≤ K * x ^ (-3 / 2 : ℝ) * (B * T^4) :=
      mul_le_mul_of_nonneg_left (hb χ hT hy₁ hy₂) (by dsimp [K]; positivity)
    _ = _ := by ring

end DirichletWeylBound.CoshLocalizedAmplitude
