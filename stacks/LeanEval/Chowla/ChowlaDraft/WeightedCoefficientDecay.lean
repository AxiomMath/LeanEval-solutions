module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.SingularCoefficientAbel

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Weighted absolute summability supplies geometric coefficient decay and Abel tails. -/

namespace ChowlaAndTwinPrimeOverFqT

open Filter Asymptotics
open scoped BigOperators

/-- A summable weighted norm series bounds each coefficient by the reciprocal radius. -/
theorem norm_le_of_weighted_summable (b : ℕ → ℝ) {z : ℝ} (hz : 0< z)
    (hb : Summable (fun n : ℕ => z^n*‖b n‖)) (n : ℕ) :
    ‖b n‖ ≤ (∑' j : ℕ, z^j*‖b j‖)*z⁻¹^n := by
  have hn := hb.le_tsum n (fun j _ => mul_nonneg (pow_nonneg hz.le _) (norm_nonneg _))
  have hp : 0< z^n := pow_pos hz _
  have h : ‖b n‖ ≤ (∑' j : ℕ, z^j*‖b j‖) / z^n :=
    (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hn)
  simpa only [div_eq_mul_inv, inv_pow] using h

/-- Choosing a radius `q^α` yields exponential decay with precisely exponent `α`. -/
theorem exists_rpow_coefficient_bound (b : ℕ → ℝ) {q α : ℝ} (hq : 0< q)
    (hb : Summable (fun n : ℕ => (q^α)^n*‖b n‖)) :
    ∃ C : ℝ, 0< C ∧ ∀ n : ℕ, ‖b n‖≤ C*q^(-α*(n : ℝ)) := by
  let S : ℝ := ∑' n : ℕ, (q^α)^n*‖b n‖
  have hS : 0≤ S := tsum_nonneg (fun n => mul_nonneg (pow_nonneg (Real.rpow_nonneg hq.le _) _) (norm_nonneg _))
  refine ⟨S+1, by linarith, fun n => ?_⟩
  have h := norm_le_of_weighted_summable b (Real.rpow_pos_of_pos hq α) hb n
  have he : (q^α)⁻¹^n=q^(-α*(n : ℝ)) := by
    rw [← Real.rpow_neg hq.le, Real.rpow_mul_natCast hq.le]
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hq.le _))

/-- Absolute summability at radius `q^α` controls every strictly slower Abel tail. -/
theorem weighted_difference_error_isLittleO_of_summable (a b : ℕ → ℝ)
    (hab : ∀ n, a (n+1)=b (n+1)-b n) {q α β : ℝ}
    (hq : 1< q) (hα : 0<α) (hβα : β<α)
    (hb : Summable (fun n : ℕ => (q^α)^n*‖b n‖)) :
    (fun N : ℕ => (∑ n ∈ Finset.range (N+1), (n : ℝ)*a n) + ∑' n, b n) =o[atTop]
      (fun N : ℕ => q^(-β*(N : ℝ))) := by
  obtain ⟨C, _, hC⟩ := exists_rpow_coefficient_bound b (zero_lt_one.trans hq) hb
  exact weighted_difference_error_isLittleO a b hab hq hα hβα hC

end ChowlaAndTwinPrimeOverFqT
