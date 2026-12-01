module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Binomial estimates for short intervals

Elementary bound `choose n t ≲ (e n / t)^t` for `t ≥ η n` and the resulting binomial-times-square-root bound for short-interval character sums.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

/-- A binomial coefficient is controlled by any larger exponential scale,
including zero exponents. -/
theorem choose_le_exp_div_pow_of_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (m t T : ℕ) (hmt : η * (m : ℝ) ≤ T) (htT : t ≤ T) :
    (m.choose t : ℝ) ≤ (Real.exp 1 / η) ^ T := by
  have hweighted : (m.choose t : ℝ) * η ^ t ≤ Real.exp (η * (m : ℝ)) := by
    calc
      (m.choose t : ℝ) * η ^ t ≤
          ((m : ℝ) ^ t / (t.factorial : ℝ)) * η ^ t :=
        mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div t m) (pow_nonneg hη.le t)
      _ = (η * (m : ℝ)) ^ t / (t.factorial : ℝ) := by
        rw [mul_pow]
        ring
      _ ≤ Real.exp (η * (m : ℝ)) := Real.pow_div_factorial_le_exp _
        (mul_nonneg hη.le (Nat.cast_nonneg m)) t
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos hη T)).mpr
  calc
    (m.choose t : ℝ) * η ^ T ≤ (m.choose t : ℝ) * η ^ t :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hη.le hη1 htT) (Nat.cast_nonneg _)
    _ ≤ Real.exp (η * (m : ℝ)) := hweighted
    _ ≤ Real.exp (T : ℝ) := Real.exp_le_exp.mpr hmt
    _ = (Real.exp 1) ^ T := by simpa only [mul_one] using Real.exp_nat_mul 1 T

/-- The numerical short-interval clause of the character-bound reduction. -/
theorem short_interval_binomial_character_bound {q η β : ℝ}
    (hq : 1 < q) (hη : 0 < η) (hη1 : η ≤ 1) (m t T : ℕ)
    (htm : (t : ℝ) ≤ η * (m : ℝ)) (hmT : η * (m : ℝ) ≤ T)
    (hscale : Real.exp 1 / η ≤ q ^ ((1 : ℝ) / 2 - β)) :
    ((m - 1).choose t : ℝ) * q ^ ((t : ℝ) / 2) ≤
      q ^ ((1 - β) * (T : ℝ)) := by
  have htT : t ≤ T := by exact_mod_cast htm.trans hmT
  have hq0 : 0 ≤ q := le_trans zero_le_one hq.le
  have hc : ((m - 1).choose t : ℝ) ≤ (q ^ ((1 : ℝ) / 2 - β)) ^ T := by
    calc
      ((m - 1).choose t : ℝ) ≤ (m.choose t : ℝ) := by
        exact_mod_cast Nat.choose_le_choose t (Nat.sub_le m 1)
      _ ≤ (Real.exp 1 / η) ^ T := choose_le_exp_div_pow_of_le hη hη1 m t T hmT htT
      _ ≤ (q ^ ((1 : ℝ) / 2 - β)) ^ T := pow_le_pow_left₀
        (div_nonneg (Real.exp_pos 1).le hη.le) hscale T
  have hp : q ^ ((t : ℝ) / 2) ≤ q ^ ((T : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hq.le
      (div_le_div_of_nonneg_right (by exact_mod_cast htT) (by norm_num))
  calc
    ((m - 1).choose t : ℝ) * q ^ ((t : ℝ) / 2) ≤
        (q ^ ((1 : ℝ) / 2 - β)) ^ T * q ^ ((T : ℝ) / 2) :=
      mul_le_mul hc hp (Real.rpow_nonneg hq0 _)
        (pow_nonneg (Real.rpow_nonneg hq0 _) T)
    _ = q ^ ((1 - β) * (T : ℝ)) := by
      rw [← Real.rpow_mul_natCast hq0, ← Real.rpow_add (lt_trans zero_lt_one hq)]
      congr 1
      ring

end ChowlaAndTwinPrimeOverFqT
