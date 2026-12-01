module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFETail
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFESeries
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.AFETruncation

/-- A conductor-dependent cutoff, with a fixed positive power of extra length. -/
noncomputable def truncationLength (θ Q : ℝ) : ℕ := Nat.ceil (Q ^ ((1 / 2 : ℝ) + θ))

/-- A Mellin shift chosen solely from the length loss. -/
noncomputable def truncationShift (θ : ℝ) : ℕ := max 1 (Nat.ceil (1 / (2 * θ)))

/-- A small loss parameter compatible with an arbitrary final epsilon. -/
noncomputable def lossParameter (ε : ℝ) : ℝ := min (ε / 8) (1 / 4)

theorem power_le_truncationLength (θ Q : ℝ) :
    Q ^ ((1 / 2 : ℝ) + θ) ≤ (truncationLength θ Q : ℝ) := Nat.le_ceil _

theorem truncationLength_pos {θ Q : ℝ} (_hθ : 0 < θ) (hQ : 1 ≤ Q) :
    1 ≤ truncationLength θ Q := by
  have h : 0 < Q ^ ((1 / 2 : ℝ) + θ) := Real.rpow_pos_of_pos (by linarith) _
  exact Nat.ceil_pos.mpr h

theorem truncationLength_le {θ Q : ℝ} (hθ : 0 ≤ θ) (hQ : 1 ≤ Q) :
    (truncationLength θ Q : ℝ) ≤ 2 * Q ^ ((1 / 2 : ℝ) + θ) := by
  have hone : 1 ≤ Q ^ ((1 / 2 : ℝ) + θ) := Real.one_le_rpow hQ (by linarith)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ Q ^ ((1 / 2 : ℝ) + θ) by positivity)
  change (Nat.ceil (Q ^ ((1 / 2 : ℝ) + θ)) : ℝ) ≤ _
  linarith

theorem truncationShift_pos (θ : ℝ) : 1 ≤ truncationShift θ := le_max_left _ _

theorem one_le_twice_shift_mul {θ : ℝ} (hθ : 0 < θ) :
    1 ≤ 2 * (truncationShift θ : ℝ) * θ := by
  have hc := Nat.le_ceil (1 / (2 * θ))
  have hm : (Nat.ceil (1 / (2 * θ)) : ℝ) ≤ truncationShift θ := by
    exact_mod_cast (le_max_right 1 (Nat.ceil (1 / (2 * θ))))
  have h := (div_le_iff₀ (show 0 < 2 * θ by positivity)).mp (hc.trans hm)
  nlinarith

/-- The chosen cutoff absorbs every tail with a sufficiently large fixed Mellin shift. -/
theorem tail_factor_le_one {θ Q : ℝ} (hθ : 0 < θ) (hθmax : θ ≤ 1 / 4)
    (hQ : 1 ≤ Q) (m : ℕ) (hm : 1 ≤ m) (hshift : 1 ≤ 2 * (m : ℝ) * θ) :
    Q ^ m * (truncationLength θ Q : ℝ) ^ ((1 / 2 : ℝ) - 2 * m) ≤ 1 := by
  have hQ0 : 0 < Q := by linarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hdec : (1 / 2 : ℝ) - 2 * m ≤ 0 := by linarith
  have hb := Real.rpow_le_rpow_of_nonpos
    (Real.rpow_pos_of_pos hQ0 _) (power_le_truncationLength θ Q) hdec
  calc
    _ ≤ Q ^ m * (Q ^ ((1 / 2 : ℝ) + θ)) ^ ((1 / 2 : ℝ) - 2 * m) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg hQ0.le _)
    _ = Q ^ ((m : ℝ) + ((1 / 2 : ℝ) + θ) * ((1 / 2 : ℝ) - 2 * m)) := by
      rw [← Real.rpow_mul hQ0.le, ← Real.rpow_natCast, ← Real.rpow_add hQ0]
    _ ≤ Q ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ (by nlinarith)
    _ = 1 := Real.rpow_zero _

theorem chosen_tail_factor_le_one {θ Q : ℝ} (hθ : 0 < θ) (hθmax : θ ≤ 1 / 4)
    (hQ : 1 ≤ Q) :
    Q ^ truncationShift θ * (truncationLength θ Q : ℝ) ^
      ((1 / 2 : ℝ) - 2 * truncationShift θ) ≤ 1 :=
  tail_factor_le_one hθ hθmax hQ _ (truncationShift_pos θ) (one_le_twice_shift_mul hθ)

/-- The square of the cutoff costs only the chosen power loss. -/
theorem truncationLength_sq_le {θ Q : ℝ} (hθ : 0 ≤ θ) (hQ : 1 ≤ Q) :
    (truncationLength θ Q : ℝ) ^ 2 ≤ 4 * Q ^ (1 + 2 * θ) := by
  have hQ0 : 0 ≤ Q := by linarith
  calc
    _ ≤ (2 * Q ^ ((1 / 2 : ℝ) + θ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (truncationLength_le hθ hQ) 2
    _ = 4 * Q ^ (1 + 2 * θ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hQ0]
      norm_num
      congr 1
      ring

theorem conductor_add_length_sq_le {θ Q : ℝ} (hθ : 0 ≤ θ) (hQ : 1 ≤ Q) :
    Q + (truncationLength θ Q : ℝ) ^ 2 ≤ 5 * Q ^ (1 + 2 * θ) := by
  have hq : Q ≤ Q ^ (1 + 2 * θ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hQ (show (1 : ℝ) ≤ 1 + 2 * θ by linarith))
  have hn := truncationLength_sq_le hθ hQ
  linarith

theorem truncationLength_rpow_le {θ Q : ℝ} (hθ : 0 ≤ θ) (hQ : 1 ≤ Q) :
    (truncationLength θ Q : ℝ) ^ θ ≤ (2 : ℝ) ^ θ * Q ^ (((1 / 2 : ℝ) + θ) * θ) := by
  have hQ0 : 0 ≤ Q := by linarith
  calc
    _ ≤ (2 * Q ^ ((1 / 2 : ℝ) + θ)) ^ θ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (truncationLength_le hθ hQ) hθ
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hQ0 _), ← Real.rpow_mul hQ0]

/-- The finite fourth-moment conductor and length factors absorb into one small power. -/
theorem finite_moment_factor_le {θ Q : ℝ} (hθ : 0 ≤ θ) (hθmax : θ ≤ 1 / 4)
    (hQ : 1 ≤ Q) :
    Q ^ (2 * θ) * (Q + (truncationLength θ Q : ℝ) ^ 2) *
      (truncationLength θ Q : ℝ) ^ θ ≤ (5 * (2 : ℝ) ^ θ) * Q ^ (1 + 5 * θ) := by
  have hQ0 : 0 < Q := by linarith
  have he : 2 * θ + (1 + 2 * θ) + ((1 / 2 : ℝ) + θ) * θ ≤ 1 + 5 * θ := by
    nlinarith [mul_le_mul_of_nonneg_left hθmax hθ]
  calc
    _ ≤ Q ^ (2 * θ) * (5 * Q ^ (1 + 2 * θ)) *
        ((2 : ℝ) ^ θ * Q ^ (((1 / 2 : ℝ) + θ) * θ)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (conductor_add_length_sq_le hθ hQ)
          (Real.rpow_nonneg hQ0.le _))
        (truncationLength_rpow_le hθ hQ) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (by positivity)
    _ = (5 * (2 : ℝ) ^ θ) *
        (Q ^ (2 * θ) * Q ^ (1 + 2 * θ) * Q ^ (((1 / 2 : ℝ) + θ) * θ)) := by ring
    _ = (5 * (2 : ℝ) ^ θ) *
        Q ^ (2 * θ + (1 + 2 * θ) + ((1 / 2 : ℝ) + θ) * θ) := by
      rw [← Real.rpow_add hQ0, ← Real.rpow_add hQ0]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ he) (by positivity)

theorem lossParameter_pos {ε : ℝ} (hε : 0 < ε) : 0 < lossParameter ε := by
  exact lt_min (by positivity) (by norm_num)

theorem lossParameter_le_quarter (ε : ℝ) : lossParameter ε ≤ 1 / 4 := min_le_right _ _

theorem lossParameter_exponent_le {ε : ℝ} (hε : 0 < ε) :
    1 + 5 * lossParameter ε ≤ 1 + ε := by
  have h := min_le_left (ε / 8) (1 / 4 : ℝ)
  have hp := lossParameter_pos hε
  change 1 + 5 * min (ε / 8) (1 / 4) ≤ 1 + ε
  change 0 < min (ε / 8) (1 / 4) at hp
  linarith

theorem finite_moment_factor_le_epsilon {ε Q : ℝ} (hε : 0 < ε) (hQ : 1 ≤ Q) :
    Q ^ (2 * lossParameter ε) * (Q + (truncationLength (lossParameter ε) Q : ℝ) ^ 2) *
      (truncationLength (lossParameter ε) Q : ℝ) ^ lossParameter ε ≤
        (5 * (2 : ℝ) ^ lossParameter ε) * Q ^ (1 + ε) :=
  (finite_moment_factor_le (lossParameter_pos hε).le (lossParameter_le_quarter ε) hQ).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ (lossParameter_exponent_le hε)) (by positivity))

/-- A common cutoff for any height window gives a uniform error for the genuine series. -/
theorem exists_uniform_weightedSeries_tail {θ : ℝ} (hθ : 0 < θ) (hθmax : θ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t Q : ℝ),
      1 ≤ Q → (q : ℝ) * (1 + |t|) ≤ Q →
      ‖AFESeries.weightedSeries χ t -
        AFESeries.smoothPolynomial χ t (truncationLength θ Q)‖ ≤ C := by
  obtain ⟨C, hC, htail⟩ :=
    AFETail.exists_weightedSeries_tail (truncationShift θ) (truncationShift_pos θ)
  refine ⟨C, hC, ?_⟩
  intro q _ χ t Q hQ hcond
  calc
    _ ≤ C * ((q : ℝ) * (1 + |t|)) ^ truncationShift θ *
        (truncationLength θ Q : ℝ) ^ ((1 / 2 : ℝ) - 2 * truncationShift θ) :=
      htail q χ t _ (truncationLength_pos hθ hQ)
    _ ≤ C * Q ^ truncationShift θ *
        (truncationLength θ Q : ℝ) ^ ((1 / 2 : ℝ) - 2 * truncationShift θ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcond _) hC.le)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = C * (Q ^ truncationShift θ *
        (truncationLength θ Q : ℝ) ^ ((1 / 2 : ℝ) - 2 * truncationShift θ)) := mul_assoc _ _ _
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left (chosen_tail_factor_le_one hθ hθmax hQ) hC.le
    _ = C := mul_one _

end DirichletWeylBound.AFETruncation
