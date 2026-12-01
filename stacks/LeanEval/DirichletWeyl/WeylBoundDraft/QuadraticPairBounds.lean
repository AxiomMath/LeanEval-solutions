module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPairCompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScatteringHorizontalBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticPairBounds
open Complex Real MeasureTheory Set QuadraticMellinPair
open scoped ComplexConjugate

lemma power_norm_kernel {φ : ℝ → ℂ} {u v : ℝ} {s : ℂ} (hs : u ≤ s.re ∧ s.re ≤ v)
    {y : ℝ} (hy : 0 < y) :
    ‖conj (φ y) * (y : ℂ) ^ s / (y : ℂ) ^ 2‖ ≤
      ‖conj (φ y) * (y : ℂ) ^ (u : ℂ) / (y : ℂ) ^ 2‖ +
        ‖conj (φ y) * (y : ℂ) ^ (v : ℂ) / (y : ℂ) ^ 2‖ := by
  have hpow : y ^ s.re ≤ y ^ u + y ^ v := by
    by_cases hy1 : 1 ≤ y
    · exact (Real.rpow_le_rpow_of_exponent_le hy1 hs.2).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hy.le _))
    · exact (Real.rpow_le_rpow_of_exponent_ge hy (le_of_not_ge hy1) hs.1).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hy.le _))
  simp only [norm_div, norm_mul, norm_conj, norm_pow, norm_real, Real.norm_eq_abs,
    abs_of_pos hy, Complex.norm_cpow_eq_rpow_re_of_pos hy, ofReal_re]
  calc
    _ ≤ ‖φ y‖ * (y ^ u + y ^ v) / y ^ 2 := by gcongr
    _ = _ := by ring

/-- Compact seed support bounds the genuine power pairing uniformly on every vertical strip. -/
lemma exists_power_bound (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) (u v : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, u ≤ s.re ∧ s.re ≤ v → ‖power φ s‖ ≤ C := by
  let B : ℝ → ℝ := fun y => ‖conj (φ y) * (y : ℂ) ^ (u : ℂ) / (y : ℂ) ^ 2‖ +
    ‖conj (φ y) * (y : ℂ) ^ (v : ℂ) / (y : ℂ) ^ 2‖
  have hi : IntegrableOn B (Ioi 0) :=
    (integrable_power φ hφ ha hs (u : ℂ)).norm.add (integrable_power φ hφ ha hs (v : ℂ)).norm
  refine ⟨∫ y in Ioi 0, B y, integral_nonneg (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)), ?_⟩
  intro s hsr
  rw [power_eq_integral]
  apply norm_integral_le_of_norm_le hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact power_norm_kernel hsr hy

lemma exists_critical_bound (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 →
      ∀ t : ℝ, ‖regularPair q φ (EisensteinCriticalDomain.criticalPoint t)‖ ≤ C := by
  obtain ⟨C, hC, hc⟩ := exists_power_bound φ hφ ha hs (1 / 2) (1 / 2)
  refine ⟨2 * C, by positivity, ?_⟩
  intro q _ χ hχ t
  unfold regularPair
  calc
    _ ≤ ‖power φ (EisensteinCriticalDomain.criticalPoint t)‖ +
        ‖QuadraticScatteringRemoval.scalar q (EisensteinCriticalDomain.criticalPoint t)‖ *
          ‖power φ (1 - EisensteinCriticalDomain.criticalPoint t)‖ := by
      simpa only [norm_mul] using norm_add_le
        (power φ (EisensteinCriticalDomain.criticalPoint t))
        (QuadraticScatteringRemoval.scalar q (EisensteinCriticalDomain.criticalPoint t) *
          power φ (1 - EisensteinCriticalDomain.criticalPoint t))
    _ ≤ C + 1 * C := add_le_add (hc _ (by norm_num [EisensteinCriticalDomain.criticalPoint]))
      (mul_le_mul (QuadraticScatteringRemoval.norm_scalar_critical_le_one χ hχ t)
        (hc _ (by norm_num [EisensteinCriticalDomain.criticalPoint])) (norm_nonneg _) zero_le_one)
    _ = _ := by ring

/-- Uniform horizontal compact-pair bounds retain only the integrable distance singularity. -/
lemma exists_horizontal_bound (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 →
      ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 5 / 4 → 1 ≤ |t| →
        ‖regularPair q φ ((σ : ℂ) + I * t)‖ ≤
          C * ScatteringHorizontalBound.weight σ * (1 + |t|) ^ 3 := by
  obtain ⟨B, hB, hb⟩ := exists_power_bound φ hφ ha hs (-(1 / 4)) (5 / 4)
  obtain ⟨G, hG, hg⟩ := ScatteringHorizontalBound.exists_bound
  refine ⟨B * (1 + G), by positivity, ?_⟩
  intro q _ χ hχ σ t hσ hσ1 ht
  have hw : 1 ≤ ScatteringHorizontalBound.weight σ := by
    unfold ScatteringHorizontalBound.weight
    have := Real.rpow_nonneg (by linarith : 0 ≤ σ - 1 / 2) (-(3 / 4 : ℝ))
    linarith
  have hH : 1 ≤ (1 + |t|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg t])
  have hS : ‖QuadraticScatteringRemoval.scalar q ((σ : ℂ) + I * t)‖ ≤
      G * ScatteringHorizontalBound.weight σ * (1 + |t|) ^ 3 := by
    rw [QuadraticScatteringRemoval.scalar_eq_actual χ hχ (by simp; linarith) ?_]
    · exact hg q χ hχ σ t hσ hσ1 ht
    · intro h
      have hi := congrArg Complex.re h
      simp at hi
      linarith
  unfold regularPair
  calc
    _ ≤ ‖power φ ((σ : ℂ) + I * t)‖ +
        ‖QuadraticScatteringRemoval.scalar q ((σ : ℂ) + I * t)‖ *
          ‖power φ (1 - ((σ : ℂ) + I * t))‖ := by
      simpa only [norm_mul] using norm_add_le (power φ ((σ : ℂ) + I * t))
        (QuadraticScatteringRemoval.scalar q ((σ : ℂ) + I * t) * power φ (1 - ((σ : ℂ) + I * t)))
    _ ≤ B + (G * ScatteringHorizontalBound.weight σ * (1 + |t|) ^ 3) * B :=
      add_le_add (hb _ (by simp; constructor <;> linarith))
        (mul_le_mul hS (hb _ (by simp; constructor <;> linarith)) (norm_nonneg _) (by positivity))
    _ ≤ _ := by nlinarith [mul_le_mul hw hH (by positivity : (0 : ℝ) ≤ 1) (by linarith)]

end DirichletWeylBound.QuadraticPairBounds
