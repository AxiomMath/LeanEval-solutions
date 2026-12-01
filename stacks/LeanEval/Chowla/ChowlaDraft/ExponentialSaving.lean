module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Exponential savings

Asymptotic lemmas: a gap between exponential rates absorbs a fixed polynomial factor, and cubic error terms from proper prime powers have every saving exponent below one half.
-/

@[expose] public section

open Filter Asymptotics

namespace ChowlaAndTwinPrimeOverFqT

/-- Any positive gap between exponential rates absorbs a fixed polynomial factor. -/
theorem isLittleO_nat_pow_mul_rpow {q a b : ℝ} (hq : 1 < q) (hab : a < b)
    (k : ℕ) :
    (fun d : ℕ ↦ (d : ℝ) ^ k * q ^ (a * (d : ℝ))) =o[atTop]
      (fun d : ℕ ↦ q ^ (b * (d : ℝ))) := by
  have h := (isLittleO_exp_mul_rpow_of_lt (k : ℝ)
    (mul_lt_mul_of_pos_left hab (Real.log_pos hq))).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Real.rpow_natCast,
    Real.rpow_def_of_pos (lt_trans zero_lt_one hq), mul_assoc, mul_comm, mul_left_comm] using h

/-- The cubic error from proper prime powers has every saving exponent below one half. -/
theorem isBigO_cubic_mul_sqrt_pow {q ε : ℝ} (hq : 1 < q) (hε : ε < 1 / 2) :
    (fun d : ℕ ↦ (d : ℝ) ^ 3 * q ^ ((d : ℝ) / 2)) =O[atTop]
      (fun d : ℕ ↦ q ^ ((1 - ε) * (d : ℝ))) := by
  have h : (1 / 2 : ℝ) < 1 - ε := by linarith
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
    (isLittleO_nat_pow_mul_rpow hq h 3).isBigO

end ChowlaAndTwinPrimeOverFqT
