module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Twin-prime numerical parameters

The rational witness `twinOmega = 2610163/100000000` certifying the field-size threshold, and its two numerical parameter conditions.
-/

namespace ChowlaAndTwinPrimeOverFqT

/-- A rational split parameter certifying the twin-prime field-size threshold. -/
noncomputable def twinOmega : ℝ := 2610163 / 100000000

/-- The twin-prime parameter `twinOmega` is positive. -/
theorem twinOmega_pos : 0 < twinOmega := by
  norm_num [twinOmega]

/-- The twin-prime parameter `twinOmega` is below `1/32`. -/
theorem twinOmega_lt_one_div_thirtyTwo : twinOmega < 1 / 32 := by
  norm_num [twinOmega]

/-- Rational upper bound for `exp(1)^2` using `exp 1 < 2.718282`. -/
private theorem exp_one_sq_lt_rational :
    (Real.exp 1) ^ 2 < (2718282 / 1000000 : ℝ) ^ 2 := by
  have he : Real.exp 1 < (2718282 / 1000000 : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 := Real.exp_pos (1 : ℝ)
  nlinarith

/-- The first twin-prime parameter condition follows from the benchmark constant. -/
theorem twinOmega_first_threshold :
    (2 * Real.exp 1 * (4 / twinOmega - 1)) ^ 2 < 685090 := by
  have he2 := exp_one_sq_lt_rational
  norm_num only [twinOmega] at *
  nlinarith

/-- The second twin-prime parameter condition follows from the benchmark constant. -/
theorem twinOmega_second_threshold :
    (Real.exp 1) ^ 2 * (1 + 50 / (1 - 32 * twinOmega)) ^ 2 < 685090 := by
  have he2 := exp_one_sq_lt_rational
  norm_num only [twinOmega] at *
  nlinarith

/-- The numerical witness simultaneously satisfies both parameter conditions. -/
theorem twinOmega_spec :
    0 < twinOmega ∧ twinOmega < 1 / 32 ∧
      (2 * Real.exp 1 * (4 / twinOmega - 1)) ^ 2 < 685090 ∧
      (Real.exp 1) ^ 2 * (1 + 50 / (1 - 32 * twinOmega)) ^ 2 < 685090 :=
  ⟨twinOmega_pos, twinOmega_lt_one_div_thirtyTwo,
    twinOmega_first_threshold, twinOmega_second_threshold⟩

end ChowlaAndTwinPrimeOverFqT
