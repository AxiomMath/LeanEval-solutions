module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DirichletPolynomialFourthMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedFourth
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ShiftedPolynomialFourth

open MeasureTheory DirichletPolynomialConvolution DirichletPolynomialFourthMoment

/-- A translated interval is contained in the enlarged symmetric interval. -/
theorem shifted_fourth_le {q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (T v : ℝ) (hT : 0 ≤ T) :
    (∫ t in -T..T, ‖polynomial N a χ (t + v)‖ ^ 4) ≤
      ∫ t in -(T + |v|)..(T + |v|), ‖polynomial N a χ t‖ ^ 4 := by
  rw [intervalIntegral.integral_comp_add_right (fun t => ‖polynomial N a χ t‖ ^ 4) v]
  apply intervalIntegral.integral_mono_interval
  · linarith [neg_abs_le v]
  · linarith
  · linarith [le_abs_self v]
  · exact Filter.Eventually.of_forall fun _ => by positivity
  · exact intervalIntegrable_fourth N a χ _ _

/-- The finite fourth moment remains uniform after any real height shift. -/
theorem exists_shifted_character_fourth_moment (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (N : ℕ), 1 ≤ N → ∀ (T : ℝ), 1 ≤ T →
      ∀ a : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2)) →
      ∀ v : ℝ,
      (∑ χ : DirichletCharacter ℂ q, ∫ t in -T..T, ‖polynomial N a χ (t + v)‖ ^ 4) ≤
        C * ((q : ℝ) * T + (N : ℝ) ^ 2) * (N : ℝ) ^ ε * (1 + |v|) := by
  obtain ⟨C, hC, hmoment⟩ := exists_character_fourth_moment ε hε
  refine ⟨C, hC, ?_⟩
  intro q inst N hN T hT a ha v
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q,
        ∫ t in -(T + |v|)..(T + |v|), ‖polynomial N a χ t‖ ^ 4 :=
      Finset.sum_le_sum fun χ _ => shifted_fourth_le N a χ T v (by linarith)
    _ ≤ C * ((q : ℝ) * (T + |v|) + (N : ℝ) ^ 2) * (N : ℝ) ^ ε :=
      hmoment q N hN (T + |v|) (by linarith [abs_nonneg v]) a ha
    _ ≤ _ := by
      have hQT : (q : ℝ) ≤ (q : ℝ) * T + (N : ℝ) ^ 2 := by
        nlinarith [(show (0 : ℝ) ≤ q from Nat.cast_nonneg q), sq_nonneg (N : ℝ)]
      have hinner : (q : ℝ) * (T + |v|) + (N : ℝ) ^ 2 ≤
          ((q : ℝ) * T + (N : ℝ) ^ 2) * (1 + |v|) := by
        nlinarith [mul_le_mul_of_nonneg_right hQT (abs_nonneg v)]
      calc
        _ ≤ C * (((q : ℝ) * T + (N : ℝ) ^ 2) * (1 + |v|)) * (N : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hC.le) (by positivity)
        _ = _ := by ring

/-- The finite polynomial has a uniform bound at every real height. -/
theorem norm_polynomial_le {q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖polynomial N a χ t‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ := by
  unfold polynomial
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_mul, ExponentialMeanSquare.norm_wave, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)

/-- Weighted polynomial powers are integrable along every translated height line. -/
theorem integrable_weighted_polynomial {q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    (hwi : Integrable w) (hw0 : ∀ v, 0 ≤ w v) (k : ℕ) :
    Integrable (fun v => w v * ‖polynomial N a χ (t + v)‖ ^ k) := by
  apply (hwi.mul_const ((∑ n ∈ Finset.Icc 1 N, ‖a n‖) ^ k)).mono'
  · exact (hw.mul (((continuous_polynomial N a χ).comp
        (continuous_const.add continuous_id)).norm.pow k)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 _) (by positivity))]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_polynomial_le N a χ (t + v)) k) (hw0 v)

/-- Product integrability used in the actual weighted fourth-moment Fubini step. -/
theorem integrable_weighted_polynomial_prod {q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (w : ℝ → ℝ) (hw : Continuous w)
    (hwi : Integrable w) (hw0 : ∀ v, 0 ≤ w v)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) :
    Integrable (fun p : ℝ × ℝ => w p.2 * ‖polynomial N a χ (p.1 + p.2)‖ ^ k)
      (μ.prod volume) := by
  apply ((hwi.mul_const ((∑ n ∈ Finset.Icc 1 N, ‖a n‖) ^ k)).comp_snd μ).mono'
  · exact ((hw.comp continuous_snd).mul (((continuous_polynomial N a χ).comp
        (continuous_fst.add continuous_snd)).norm.pow k)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 _) (by positivity))]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_polynomial_le N a χ (p.1 + p.2)) k) (hw0 p.2)

/-- The fourth-power integral in the height variable has an integrable weighted shift. -/
theorem integrable_weighted_shifted_fourth {q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (T : ℝ) (hT : 0 ≤ T)
    (w : ℝ → ℝ) (hw : Continuous w) (hwi : Integrable w) (hw0 : ∀ v, 0 ≤ w v) :
    Integrable (fun v => w v * ∫ t in -T..T, ‖polynomial N a χ (t + v)‖ ^ 4) := by
  have hi := (integrable_weighted_polynomial_prod N a χ w hw hwi hw0
    (volume.restrict (Set.Ioc (-T) T)) 4).integral_prod_right
  simpa only [integral_const_mul, intervalIntegral.integral_of_le (by linarith : -T ≤ T)] using hi

/-- Gaussian or other integrable shift averages preserve the finite fourth moment. -/
theorem exists_weighted_shifted_fourth (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (N : ℕ), 1 ≤ N → ∀ (T : ℝ), 1 ≤ T →
      ∀ a : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2)) →
      ∀ w : ℝ → ℝ, Continuous w → Integrable w → (∀ v, 0 ≤ w v) →
      Integrable (fun v => w v * (1 + |v|)) →
      (∑ χ : DirichletCharacter ℂ q,
        ∫ v, w v * (∫ t in -T..T, ‖polynomial N a χ (t + v)‖ ^ 4)) ≤
        C * ((q : ℝ) * T + (N : ℝ) ^ 2) * (N : ℝ) ^ ε * (∫ v, w v * (1 + |v|)) := by
  obtain ⟨C, hC, hshift⟩ := exists_shifted_character_fourth_moment ε hε
  refine ⟨C, hC, ?_⟩
  intro q inst N hN T hT a ha w hw hwi hw0 hwi1
  rw [← integral_finsetSum _ (fun χ _ =>
    integrable_weighted_shifted_fourth N a χ T (by linarith) w hw hwi hw0)]
  simp_rw [← Finset.mul_sum]
  have hpoint (v : ℝ) := mul_le_mul_of_nonneg_left
    (hshift q N hN T hT a ha v) (hw0 v)
  calc
    _ ≤ ∫ v, (C * ((q : ℝ) * T + (N : ℝ) ^ 2) * (N : ℝ) ^ ε) *
        (w v * (1 + |v|)) := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun v => mul_nonneg (hw0 v)
          (Finset.sum_nonneg fun χ _ => intervalIntegral.integral_nonneg (by linarith)
            (fun _ _ => by positivity))
      · exact hwi1.const_mul _
      · exact Filter.Eventually.of_forall fun v => (hpoint v).trans_eq (by ring)
    _ = _ := integral_const_mul _ _

/-- Pointwise fourth-power majorization for a weighted polynomial norm. -/
theorem fourth_le_of_weighted_norm {q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) (w : ℝ → ℝ)
    (hw : Continuous w) (hwi : Integrable w) (hw0 : ∀ v, 0 ≤ w v)
    (A D : ℝ) (hA : 0 < A) (_hD : 0 ≤ D) (hmass : ∫ v, w v ≤ A)
    (z : ℂ) (hz : ‖z‖ ≤ D * ∫ v, w v * ‖polynomial N a χ (t + v)‖) :
    ‖z‖ ^ 4 ≤ D ^ 4 * A ^ 3 * ∫ v, w v * ‖polynomial N a χ (t + v)‖ ^ 4 := by
  have hi1 : Integrable (fun v => w v * ‖polynomial N a χ (t + v)‖) := by
    simpa using integrable_weighted_polynomial N a χ t w hw hwi hw0 1
  have hfour := WeightedFourth.integral_fourth_le w
    (fun v => ‖polynomial N a χ (t + v)‖) hw0 hwi hi1
    (integrable_weighted_polynomial N a χ t w hw hwi hw0 4) A hA hmass
  calc
    _ ≤ (D * ∫ v, w v * ‖polynomial N a χ (t + v)‖) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hz 4
    _ = D ^ 4 * (∫ v, w v * ‖polynomial N a χ (t + v)‖) ^ 4 := mul_pow _ _ _
    _ ≤ D ^ 4 * (A ^ 3 * ∫ v, w v * ‖polynomial N a χ (t + v)‖ ^ 4) :=
      mul_le_mul_of_nonneg_left hfour (by positivity)
    _ = _ := by ring

/-- Average any family dominated by weighted norms of translated finite polynomials. -/
theorem smoothed_fourth_le {q : ℕ} [NeZero q] (N : ℕ) (a : ℕ → ℂ)
    (T : ℝ) (hT : 0 ≤ T) (w : ℝ → ℝ)
    (hw : Continuous w) (hwi : Integrable w) (hw0 : ∀ v, 0 ≤ w v)
    (A D : ℝ) (hA : 0 < A) (hD : 0 ≤ D) (hmass : ∫ v, w v ≤ A)
    (S : DirichletCharacter ℂ q → ℝ → ℂ)
    (hS : ∀ χ t, t ∈ Set.Icc (-T) T →
      ‖S χ t‖ ≤ D * ∫ v, w v * ‖polynomial N a χ (t + v)‖) :
    (∑ χ : DirichletCharacter ℂ q, ∫ t in -T..T, ‖S χ t‖ ^ 4) ≤
      D ^ 4 * A ^ 3 * ∑ χ : DirichletCharacter ℂ q,
        ∫ v, w v * (∫ t in -T..T, ‖polynomial N a χ (t + v)‖ ^ 4) := by
  have hab : -T ≤ T := by linarith
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro χ _
  have hi := integrable_weighted_polynomial_prod N a χ w hw hwi hw0
    (volume.restrict (Set.Ioc (-T) T)) 4
  rw [intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ t in Set.Ioc (-T) T, D ^ 4 * A ^ 3 *
        (∫ v, w v * ‖polynomial N a χ (t + v)‖ ^ 4) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
        (hi.integral_prod_left.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact fourth_le_of_weighted_norm N a χ t w hw hwi hw0 A D hA hD hmass
        (S χ t) (hS χ t ⟨ht.1.le, ht.2⟩)
    _ = D ^ 4 * A ^ 3 * (∫ v, ∫ t in Set.Ioc (-T) T,
        w v * ‖polynomial N a χ (t + v)‖ ^ 4) := by
      rw [integral_const_mul, integral_integral_swap hi]
    _ = _ := by simp_rw [integral_const_mul, intervalIntegral.integral_of_le hab]

end DirichletWeylBound.ShiftedPolynomialFourth
