module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Vanishing in an integer-valued valuation gives multiplicity after taking a power. -/
namespace ChowlaAndTwinPrimeOverFqT
open scoped WithZero
open WithZero

/-- Discreteness turns a strict unit bound into one full unit of vanishing, including zero. -/
theorem withZero_le_exp_neg_one_of_lt_one {x : ℤᵐ⁰} (hx : x < 1) :
    x ≤ exp (-1 : ℤ) := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_le
  have hl : log x < (0 : ℤ) := by
    simpa only [log_one] using (log_lt_log hx0 one_ne_zero).mpr hx
  exact (log_le_iff_le_exp hx0).mp (by omega)

/-- An rth power of a vanishing element has valuation at most exp(-r), also when r=0. -/
theorem valuation_pow_le_exp_neg_nat {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)
    {U : K} (hU : v U < 1) (r : ℕ) : v (U^r) ≤ exp (-(r : ℤ)) := by
  rw [map_pow]
  calc
    _ ≤ exp (-1 : ℤ)^r := pow_le_pow_left₀ zero_le (withZero_le_exp_neg_one_of_lt_one hU) r
    _ = _ := by rw [←exp_nsmul]; congr 1; simp

/-- A nonzero rth power keeps nonzeroness and the actual multiplicity bound. -/
theorem valuation_rth_power_multiplicity {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)
    {H U : K} {r : ℕ} (hH : H=U^r) (hU : U≠0) (hvan : v U < 1) :
    H≠0 ∧ v H ≤ exp (-(r : ℤ)) := by
  subst H
  exact ⟨pow_ne_zero _ hU,valuation_pow_le_exp_neg_nat v hvan r⟩

end ChowlaAndTwinPrimeOverFqT
