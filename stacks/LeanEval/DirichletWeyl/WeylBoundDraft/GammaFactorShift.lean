module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaVerticalShift
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

open Complex Set

namespace DirichletWeylBound.GammaFactorShift

/-- The real Gamma factor's norm in separated real and imaginary coordinates. -/
theorem norm_GammaReal (x t : ℝ) :
    ‖Gammaℝ ((x : ℂ) + I * t)‖ =
      Real.pi ^ (-x / 2) * ‖Gamma (((x / 2 : ℝ) : ℂ) + I * (t / 2 : ℝ))‖ := by
  rw [Gammaℝ, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  congr 1
  · simp
  · congr 2
    push_cast
    ring

/-- Vertical translation of Γℝ has a uniform exponential cost on a right half-plane. -/
theorem GammaReal_vertical_shift {x : ℝ} (hx : (1 / 4 : ℝ) ≤ x) (t v : ℝ) :
    ‖Gammaℝ ((x : ℂ) + I * ((t + v : ℝ) : ℂ))‖ ≤
      Real.exp (6 * |v|) * ‖Gammaℝ ((x : ℂ) + I * t)‖ := by
  rw [norm_GammaReal, norm_GammaReal]
  have h := Submission.GammaVerticalShift.Gamma_vertical_shift
    (a := x / 2) (by linarith) (t / 2) (v / 2)
  have hsum : t / 2 + v / 2 = (t + v) / 2 := by ring
  have he : 12 * |v / 2| = 6 * |v| := by rw [abs_div]; norm_num; ring
  rw [hsum, he] at h
  calc
    _ ≤ Real.pi ^ (-x / 2) *
        (Real.exp (6 * |v|) * ‖Gamma (((x / 2 : ℝ) : ℂ) + I * (t / 2 : ℝ))‖) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg Real.pi_pos.le _)
    _ = _ := by ring

/-- The real base of the Gamma factor at the critical line records only parity. -/
noncomputable def parityBase {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ := by
  classical
  exact if χ.Even then 1 / 2 else 3 / 2

theorem parityBase_bounds {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (1 / 2 : ℝ) ≤ parityBase χ ∧ parityBase χ ≤ 3 / 2 := by
  classical
  unfold parityBase
  split_ifs <;> norm_num

theorem gammaFactor_eq_GammaReal {q : ℕ} (χ : DirichletCharacter ℂ q) (σ t : ℝ) :
    χ.gammaFactor (((1 / 2 + σ : ℝ) : ℂ) + I * t) =
      Gammaℝ (((parityBase χ + σ : ℝ) : ℂ) + I * t) := by
  classical
  unfold DirichletCharacter.gammaFactor parityBase
  split_ifs
  · rfl
  · congr 1
    push_cast
    ring

/-- The actual Dirichlet gamma factor has vertical cost `exp (6 |v|)`. -/
theorem gammaFactor_vertical_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (t v : ℝ) :
    ‖χ.gammaFactor (1 / 2 + I * t + I * v)‖ ≤
      Real.exp (6 * |v|) * ‖χ.gammaFactor (1 / 2 + I * t)‖ := by
  have h := GammaReal_vertical_shift (x := parityBase χ)
    (by linarith [(parityBase_bounds χ).1]) t v
  have hid (u : ℝ) : χ.gammaFactor (1 / 2 + I * u) = Gammaℝ ((parityBase χ : ℂ) + I * u) := by
    simpa using gammaFactor_eq_GammaReal χ 0 u
  rw [← hid (t + v), ← hid t] at h
  simpa only [ofReal_add, mul_add, add_assoc] using h

/-- The recurrence grows at most polynomially along every fixed even real shift. -/
theorem exists_GammaReal_integer_shift (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ x t : ℝ, (1 / 2 : ℝ) ≤ x → x ≤ 3 / 2 →
      ‖Gammaℝ (((x + 2 * m : ℝ) : ℂ) + I * t)‖ ≤
        C * (1 + |t|) ^ m * ‖Gammaℝ ((x : ℂ) + I * t)‖ := by
  induction m with
  | zero =>
      refine ⟨1, by norm_num, ?_⟩
      intros
      simp
  | succ m ih =>
      obtain ⟨C, hC, hbound⟩ := ih
      refine ⟨C * (2 * (m : ℝ) + 3), by positivity, ?_⟩
      intro x t hx hx'
      have hx0 : 0 < x + 2 * (m : ℝ) := by positivity
      have hz : ((x + 2 * m : ℝ) : ℂ) + I * t ≠ 0 := by
        intro heq
        have hre := congrArg Complex.re heq
        simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_re] at hre
        linarith
      have hrec := Complex.Gammaℝ_add_two hz
      have harg : (((x + 2 * m : ℝ) : ℂ) + I * t) + 2 =
          ((x + 2 * (m + 1 : ℕ) : ℝ) : ℂ) + I * t := by
        push_cast
        ring
      rw [harg] at hrec
      have hnorm : ‖((x + 2 * m : ℝ) : ℂ) + I * t‖ ≤
          (2 * (m : ℝ) + 3) * (1 + |t|) := by
        calc
          _ ≤ ‖((x + 2 * m : ℝ) : ℂ)‖ + ‖I * (t : ℂ)‖ := norm_add_le _ _
          _ = x + 2 * (m : ℝ) + |t| := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, norm_mul, norm_I,
              one_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ _ := by nlinarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) m]
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      calc
        _ = (‖Gammaℝ (((x + 2 * m : ℝ) : ℂ) + I * t)‖ *
            ‖((x + 2 * m : ℝ) : ℂ) + I * t‖) / 2 / Real.pi := by
          rw [hrec, norm_div, norm_div, norm_mul]
          simp [abs_of_pos Real.pi_pos]
        _ ≤ ‖Gammaℝ (((x + 2 * m : ℝ) : ℂ) + I * t)‖ *
            ‖((x + 2 * m : ℝ) : ℂ) + I * t‖ :=
          (div_le_self (by positivity) hpi).trans (div_le_self (by positivity) (by norm_num))
        _ ≤ (C * (1 + |t|) ^ m * ‖Gammaℝ ((x : ℂ) + I * t)‖) *
            ((2 * (m : ℝ) + 3) * (1 + |t|)) :=
          mul_le_mul (hbound x t hx hx') hnorm (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_succ]; ring

/-- Integer right-line shifts of the actual Dirichlet gamma factor, for every character. -/
theorem exists_gammaFactor_integer_shift (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t v : ℝ),
      ‖χ.gammaFactor (1 / 2 + I * t + ((2 * m : ℕ) : ℂ) + I * v)‖ ≤
        C * (1 + |t|) ^ m * (1 + |v|) ^ m * Real.exp (6 * |v|) *
          ‖χ.gammaFactor (1 / 2 + I * t)‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_GammaReal_integer_shift m
  refine ⟨C, hC, ?_⟩
  intro q χ t v
  have hparity := parityBase_bounds χ
  have h := hbound (parityBase χ) (t + v) hparity.1 hparity.2
  have hv := GammaReal_vertical_shift (x := parityBase χ) (by linarith) t v
  have hh : (1 + |t + v|) ^ m ≤ (1 + |t|) ^ m * (1 + |v|) ^ m := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [abs_add_le t v, mul_nonneg (abs_nonneg t) (abs_nonneg v)]
  have hid (u : ℝ) : χ.gammaFactor (1 / 2 + I * u) = Gammaℝ ((parityBase χ : ℂ) + I * u) := by
    simpa using gammaFactor_eq_GammaReal χ 0 u
  have harg : (1 / 2 + I * t + ((2 * m : ℕ) : ℂ) + I * v) =
      (((1 / 2 + 2 * m : ℝ) : ℂ) + I * ((t + v : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [harg, gammaFactor_eq_GammaReal, hid t]
  calc
    _ ≤ C * (1 + |t + v|) ^ m * ‖Gammaℝ ((parityBase χ : ℂ) + I * ((t + v : ℝ) : ℂ))‖ := h
    _ ≤ (C * ((1 + |t|) ^ m * (1 + |v|) ^ m)) *
        (Real.exp (6 * |v|) * ‖Gammaℝ ((parityBase χ : ℂ) + I * t)‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh hC.le) hv (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The ordinary Gamma small horizontal-shift bound with the exact proportional exponent one. -/
theorem exists_Gamma_small_shift_sharp : ∃ C : ℝ, 0 < C ∧
    ∀ a δ t : ℝ, (1 / 8 : ℝ) ≤ a → a ≤ 1 → 0 ≤ δ → δ ≤ 1 / 4 →
      ‖Gamma (((a + δ : ℝ) : ℂ) + I * t)‖ ≤
        C * (1 + |t|) ^ δ * ‖Gamma ((a : ℂ) + I * t)‖ := by
  obtain ⟨K, hK, hKbound⟩ := Submission.GammaRatio.real_Gamma_ratio_compact
  refine ⟨8 * Real.exp 2 * K, by positivity, ?_⟩
  intro a δ t ha ha' hδ hδ'
  have ha0 : 0 < a := by linarith
  have hGa : 0 < ‖Gamma (a : ℂ)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using ha0))
  have hk := hKbound a (a + δ) ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩
  have he := Submission.GammaRatio.exp_ratio_factor_le ha hδ hδ' t
  have hg := Submission.GammaRatio.Gamma_ratio_le ha0 hδ t
  apply le_of_mul_le_mul_right _ hGa
  calc
    _ ≤ Real.exp (δ / a + δ * Submission.GammaRatio.logFactor t a / 2) *
        ‖Gamma ((a + δ : ℝ) : ℂ)‖ * ‖Gamma ((a : ℂ) + I * t)‖ := hg
    _ ≤ ((8 * Real.exp 2) * (1 + |t|) ^ δ) *
        (K * ‖Gamma (a : ℂ)‖) * ‖Gamma ((a : ℂ) + I * t)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul he hk (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Sharp small horizontal shifts of Γℝ cost precisely the height exponent `σ/2`. -/
theorem exists_GammaReal_small_shift : ∃ C : ℝ, 0 < C ∧
    ∀ x σ t : ℝ, (1 / 4 : ℝ) ≤ x → x ≤ 2 → 0 ≤ σ → σ ≤ 1 / 2 →
      ‖Gammaℝ (((x + σ : ℝ) : ℂ) + I * t)‖ ≤
        C * (1 + |t|) ^ (σ / 2) * ‖Gammaℝ ((x : ℂ) + I * t)‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_Gamma_small_shift_sharp
  refine ⟨C, hC, ?_⟩
  intro x σ t hx hx' hσ hσ'
  have h := hbound (x / 2) (σ / 2) (t / 2) (by linarith) (by linarith)
    (by positivity) (by linarith)
  have hsum : x / 2 + σ / 2 = (x + σ) / 2 := by ring
  rw [hsum] at h
  have hpi : Real.pi ^ (-(x + σ) / 2) ≤ Real.pi ^ (-x / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
  have hheight : (1 + |t / 2|) ^ (σ / 2) ≤ (1 + |t|) ^ (σ / 2) := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [abs_div]
    norm_num

  rw [norm_GammaReal, norm_GammaReal]
  calc
    _ ≤ Real.pi ^ (-x / 2) *
        (C * (1 + |t / 2|) ^ (σ / 2) * ‖Gamma (((x / 2 : ℝ) : ℂ) + I * (t / 2 : ℝ))‖) :=
      mul_le_mul hpi h (norm_nonneg _) (Real.rpow_nonneg Real.pi_pos.le _)
    _ ≤ Real.pi ^ (-x / 2) *
        (C * (1 + |t|) ^ (σ / 2) * ‖Gamma (((x / 2 : ℝ) : ℂ) + I * (t / 2 : ℝ))‖) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg Real.pi_pos.le _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hheight hC.le) (norm_nonneg _)
    _ = _ := by ring

/-- Small complex shifts of the actual Dirichlet gamma factor retain the sharp height exponent. -/
theorem exists_gammaFactor_small_shift : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (σ t v : ℝ), 0 ≤ σ → σ ≤ 1 / 2 →
      ‖χ.gammaFactor (1 / 2 + I * t + (σ : ℂ) + I * v)‖ ≤
        C * (1 + |t|) ^ (σ / 2) * Real.exp (6 * |v|) *
          ‖χ.gammaFactor (1 / 2 + I * t)‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_GammaReal_small_shift
  refine ⟨C, hC, ?_⟩
  intro q χ σ t v hσ hσ'
  have hparity := parityBase_bounds χ
  have h := hbound (parityBase χ) σ t (by linarith) (by linarith) hσ hσ'
  have hv := GammaReal_vertical_shift (x := parityBase χ + σ) (by linarith) t v
  have hid : χ.gammaFactor (1 / 2 + I * t) = Gammaℝ ((parityBase χ : ℂ) + I * t) := by
    simpa using gammaFactor_eq_GammaReal χ 0 t
  have harg : (1 / 2 + I * t + (σ : ℂ) + I * v) =
      (((1 / 2 + σ : ℝ) : ℂ) + I * ((t + v : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [harg, gammaFactor_eq_GammaReal, hid]
  calc
    _ ≤ Real.exp (6 * |v|) * ‖Gammaℝ (((parityBase χ + σ : ℝ) : ℂ) + I * t)‖ := hv
    _ ≤ Real.exp (6 * |v|) *
        (C * (1 + |t|) ^ (σ / 2) * ‖Gammaℝ ((parityBase χ : ℂ) + I * t)‖) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by ring

end DirichletWeylBound.GammaFactorShift
