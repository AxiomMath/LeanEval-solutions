module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ExponentialSaving

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Exact Abel summation and power-saving tails for regularized Euler coefficients. -/

namespace ChowlaAndTwinPrimeOverFqT

open Filter Asymptotics
open scoped BigOperators

/-- Weighted first differences telescope to a boundary term minus the unweighted sum. -/
theorem sum_range_weighted_difference (a b : ℕ → ℝ)
    (hab : ∀ n, a (n+1)=b (n+1)-b n) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1), (n : ℝ)*a n) =
      (N : ℝ)*b N-∑ n ∈ Finset.range N, b n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, hab N, Finset.sum_range_succ]
    push_cast
    ring

/-- The error from the limiting weighted sum is an exact boundary term and a tail. -/
theorem weighted_difference_error_eq (a b : ℕ → ℝ)
    (hab : ∀ n, a (n+1)=b (n+1)-b n) (hb : Summable b) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1), (n : ℝ)*a n) + ∑' n, b n =
      (N : ℝ)*b N + ∑' n, b (n+N) := by
  rw [sum_range_weighted_difference a b hab N, ← hb.sum_add_tsum_nat_add N]
  ring

/-- Geometric coefficient control bounds the weighted first-difference error explicitly. -/
theorem norm_weighted_difference_error_le (a b : ℕ → ℝ)
    (hab : ∀ n, a (n+1)=b (n+1)-b n) {C r : ℝ}
    (hr : 0≤ r) (hr1 : r<1) (hbound : ∀ n, ‖b n‖≤ C*r^n) (N : ℕ) :
    ‖(∑ n ∈ Finset.range (N+1), (n : ℝ)*a n) + ∑' n, b n‖ ≤
      C*(N : ℝ)*r^N + (C/(1-r))*r^N := by
  have hgeom := hasSum_geometric_of_lt_one hr hr1
  have hb : Summable b := (hgeom.summable.mul_left C).of_norm_bounded hbound
  have htail : ‖∑' n, b (n+N)‖ ≤ (C*r^N)*(1-r)⁻¹ := by
    apply tsum_of_norm_bounded (hgeom.mul_left (C*r^N))
    intro n
    calc
      ‖b (n+N)‖ ≤ C*r^(n+N) := hbound _
      _ = (C*r^N)*r^n := by rw [pow_add]; ring
  rw [weighted_difference_error_eq a b hab hb N]
  calc
    _ ≤ ‖(N : ℝ)*b N‖ + ‖∑' n, b (n+N)‖ := norm_add_le _ _
    _ ≤ (N : ℝ)*(C*r^N) + (C*r^N)*(1-r)⁻¹ := by
      apply add_le_add _ htail
      rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg N)]
      exact mul_le_mul_of_nonneg_left (hbound N) (Nat.cast_nonneg N)
    _ = _ := by ring

/-- Any strictly smaller exponent than coefficient decay controls the weighted
partial-sum error, with the limiting constant given by the complete regularized sum. -/
theorem weighted_difference_error_isLittleO (a b : ℕ → ℝ)
    (hab : ∀ n, a (n+1)=b (n+1)-b n) {q α β C : ℝ}
    (hq : 1< q) (hα : 0<α) (hβα : β<α)
    (hbound : ∀ n, ‖b n‖≤ C*q^(-α*(n : ℝ))) :
    (fun N : ℕ => (∑ n ∈ Finset.range (N+1), (n : ℝ)*a n) + ∑' n, b n) =o[atTop]
      (fun N : ℕ => q^(-β*(N : ℝ))) := by
  let r := q^(-α)
  have hq0 : 0< q := lt_trans zero_lt_one hq
  have hr : 0≤ r := Real.rpow_nonneg hq0.le _
  have hr1 : r<1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hrpow (N : ℕ) : r^N=q^(-α*(N : ℝ)) := by
    dsimp [r]
    exact (Real.rpow_mul_natCast hq0.le _ _).symm
  have hbn : ∀ n, ‖b n‖≤ C*r^n := by intro n; rw [hrpow]; exact hbound n
  have h1 : (fun N : ℕ => C*(N : ℝ)*q^(-α*(N : ℝ))) =o[atTop]
      (fun N : ℕ => q^(-β*(N : ℝ))) := by
    simpa only [pow_one, mul_assoc] using
      (isLittleO_nat_pow_mul_rpow hq (neg_lt_neg hβα) 1).const_mul_left C
  have h0 : (fun N : ℕ => (C/(1-r))*q^(-α*(N : ℝ))) =o[atTop]
      (fun N : ℕ => q^(-β*(N : ℝ))) := by
    simpa only [pow_zero, one_mul] using
      (isLittleO_nat_pow_mul_rpow hq (neg_lt_neg hβα) 0).const_mul_left (C/(1-r))
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [(h1.add h0).bound hc] with N hN
  have hb := norm_weighted_difference_error_le a b hab hr hr1 hbn N
  rw [hrpow] at hb
  exact hb.trans ((le_abs_self _).trans hN)

end ChowlaAndTwinPrimeOverFqT
