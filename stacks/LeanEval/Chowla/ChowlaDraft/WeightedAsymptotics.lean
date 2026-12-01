module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ExponentialSaving

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Weighted error bookkeeping

Removing degree-squared weights and shrinking the saving exponent preserve exponential error bounds; the proper-power counting error is negligible at every saving below one half.
-/

namespace Submission.ChowlaAndTwinPrimeOverFqT

open Filter Asymptotics

/-- Removing the degree-squared weight preserves any common error bound. -/
theorem isBigO_remove_degree_square {W N M g : ℕ → ℝ}
    (hW : (fun d => W d - M d) =O[atTop] g)
    (hN : (fun d => W d - (d : ℝ)^2 * N d) =O[atTop] g) :
    (fun d => N d - M d / (d : ℝ)^2) =O[atTop] g := by
  apply Asymptotics.IsBigO.trans ?_ (hW.sub hN)
  apply Asymptotics.IsBigO.of_bound'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd2 : (1 : ℝ) ≤ (d : ℝ)^2 := by nlinarith
  have heq : N d - M d / (d : ℝ)^2 =
      ((W d - M d) - (W d - (d : ℝ)^2 * N d)) / (d : ℝ)^2 := by
    field_simp
    ring
  rw [heq, norm_div, Real.norm_of_nonneg (sq_nonneg _)]
  exact div_le_self (norm_nonneg _) hd2

/-- Decreasing the saving exponent enlarges the exponential error scale. -/
theorem isBigO_pow_saving_mono {q a b : ℝ} (hq : 1 < q) (hba : b ≤ a) :
    (fun d : ℕ => (q^d)^(1-a)) =O[atTop]
      (fun d : ℕ => (q^d)^(1-b)) := by
  apply Asymptotics.IsBigO.of_bound'
  filter_upwards [] with d
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hq.le) (by linarith)

/-- The finite proper-power counting error is negligible at every saving below one half. -/
theorem isBigO_proper_power_error {q ε : ℝ} (hq : 1 < q) (hε : ε < 1/2) :
    (fun d : ℕ => 2 * (d : ℝ)^3 * q^(d/2)) =O[atTop]
      (fun d : ℕ => (q^d)^(1-ε)) := by
  have h := (_root_.ChowlaAndTwinPrimeOverFqT.isBigO_cubic_mul_sqrt_pow hq hε).const_mul_left 2
  have heq : (fun d : ℕ => q ^ ((1-ε) * (d : ℝ))) =
      (fun d : ℕ => (q^d)^(1-ε)) := by
    funext d
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [heq] at h
  apply Asymptotics.IsBigO.trans ?_ h
  apply Asymptotics.IsBigO.of_bound'
  filter_upwards [] with d
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hfloor : ((d/2 : ℕ) : ℝ) ≤ (d : ℝ)/2 := by
    have hn := Nat.div_mul_le_self d 2
    have hn' : ((d/2 : ℕ) : ℝ)*2 ≤ d := by exact_mod_cast hn
    linarith
  have hpow : q^(d/2) ≤ q^((d : ℝ)/2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq.le hfloor
  nlinarith [mul_nonneg (show 0 ≤ (d : ℝ)^3 by positivity) (sub_nonneg.mpr hpow)]

end Submission.ChowlaAndTwinPrimeOverFqT
