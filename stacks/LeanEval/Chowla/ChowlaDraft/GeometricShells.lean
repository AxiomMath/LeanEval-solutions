module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Sums over geometric shells

Little-o estimates for sums over geometric shells `q^k` up to a logarithmic cutoff, together with floor-of-log facts relating the cutoff to a real norm bound.
-/

@[expose] public section

open Filter Asymptotics
open scoped BigOperators

namespace ChowlaAndTwinPrimeOverFqT

/-- Summing a sequence negligible compared with a growing geometric sequence
preserves negligibility at the final geometric scale. -/
theorem isLittleO_sum_range_geometric {E : Type*} [NormedAddCommGroup E]
    {q : ℝ} (hq : 1 < q) {a : ℕ → E}
    (ha : a =o[atTop] (fun d : ℕ ↦ q ^ d)) :
    (fun D : ℕ ↦ ∑ d ∈ Finset.range (D + 1), a d) =o[atTop]
      (fun D : ℕ ↦ q ^ D) := by
  have hq0 : 0 ≤ q := le_trans zero_le_one hq.le
  have hsum : Tendsto (fun D : ℕ ↦ ∑ d ∈ Finset.range D, q ^ d) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro D
    calc
      (D : ℝ) = ∑ d ∈ Finset.range D, (1 : ℝ) := by simp
      _ ≤ ∑ d ∈ Finset.range D, q ^ d :=
        Finset.sum_le_sum fun d _ ↦ one_le_pow₀ hq.le
  have ha' := (ha.sum_range (fun d ↦ pow_nonneg hq0 d) hsum).comp_tendsto
    (tendsto_add_atTop_nat 1)
  have hg : (fun D : ℕ ↦ ∑ d ∈ Finset.range (D + 1), q ^ d) =O[atTop]
      (fun D : ℕ ↦ q ^ D) := by
    apply IsBigO.of_bound (q / (q - 1))
    filter_upwards [] with D
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun d _ ↦ pow_nonneg hq0 d),
      Real.norm_of_nonneg (pow_nonneg hq0 D), geom_sum_eq (ne_of_gt hq)]
    calc
      (q ^ (D + 1) - 1) / (q - 1) ≤ q ^ (D + 1) / (q - 1) :=
        div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_nonneg.mpr hq.le)
      _ = q / (q - 1) * q ^ D := by rw [pow_succ]; ring
  exact ha'.trans_isBigO hg

/-- A degree cutoff that tends to infinity and stays below the real norm bound
transports geometric-shell cancellation to a real-cutoff little-o estimate. -/
theorem isLittleO_sum_range_geometric_cutoff {E : Type*} [NormedAddCommGroup E]
    {q : ℝ} (hq : 1 < q) {a : ℕ → E}
    (ha : a =o[atTop] (fun d : ℕ ↦ q ^ d))
    {D : ℝ → ℕ} (hD : Tendsto D atTop atTop)
    (hbound : ∀ᶠ X in atTop, q ^ D X ≤ X) :
    (fun X : ℝ ↦ ∑ d ∈ Finset.range (D X + 1), a d) =o[atTop] id := by
  have hsum := (isLittleO_sum_range_geometric hq ha).comp_tendsto hD
  apply hsum.trans_isBigO
  apply IsBigO.of_bound 1
  filter_upwards [hbound] with X hX
  simpa only [Function.comp_apply, id_eq, one_mul,
    Real.norm_of_nonneg (pow_nonneg (le_trans zero_le_one hq.le) (D X)), Real.norm_eq_abs] using
      hX.trans (le_abs_self X)

/-- The natural logarithmic degree cutoff tends to infinity. -/
theorem tendsto_nat_floor_logb_atTop {q : ℝ} (hq : 1 < q) :
    Tendsto (fun X : ℝ ↦ ⌊Real.logb q X⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_logb_atTop hq)

/-- The last included geometric shell lies below any real cutoff at least one. -/
theorem pow_nat_floor_logb_le {q X : ℝ} (hq : 1 < q) (hX : 1 ≤ X) :
    q ^ ⌊Real.logb q X⌋₊ ≤ X := by
  calc
    q ^ ⌊Real.logb q X⌋₊ = q ^ (⌊Real.logb q X⌋₊ : ℝ) :=
      (Real.rpow_natCast q _).symm
    _ ≤ q ^ Real.logb q X :=
      Real.rpow_le_rpow_of_exponent_le hq.le (Nat.floor_le (Real.logb_nonneg hq hX))
    _ = X := Real.rpow_logb (lt_trans zero_lt_one hq) (ne_of_gt hq)
      (lt_of_lt_of_le zero_lt_one hX)

/-- The first omitted geometric shell lies strictly above the real cutoff. -/
theorem lt_pow_nat_floor_logb_add_one {q X : ℝ} (hq : 1 < q) (hX : 0 < X) :
    X < q ^ (⌊Real.logb q X⌋₊ + 1) := by
  calc
    X = q ^ Real.logb q X :=
      (Real.rpow_logb (lt_trans zero_lt_one hq) (ne_of_gt hq) hX).symm
    _ < q ^ ((⌊Real.logb q X⌋₊ : ℝ) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt hq (Nat.lt_floor_add_one _)
    _ = q ^ (⌊Real.logb q X⌋₊ + 1) := by rw [← Nat.cast_add_one, Real.rpow_natCast]

/-- Degree-wise geometric cancellation implies cancellation up to a real norm cutoff. -/
theorem isLittleO_sum_range_nat_floor_logb {E : Type*} [NormedAddCommGroup E]
    {q : ℝ} (hq : 1 < q) {a : ℕ → E}
    (ha : a =o[atTop] (fun d : ℕ ↦ q ^ d)) :
    (fun X : ℝ ↦ ∑ d ∈ Finset.range (⌊Real.logb q X⌋₊ + 1), a d) =o[atTop] id := by
  apply isLittleO_sum_range_geometric_cutoff hq ha (tendsto_nat_floor_logb_atTop hq)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  exact pow_nat_floor_logb_le hq hX

end ChowlaAndTwinPrimeOverFqT
