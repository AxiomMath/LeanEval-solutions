import Mathlib
import LeanEval.Chowla.ChowlaDraft.TwinInterface
import LeanEval.Chowla.ChowlaDraft.WeightedAsymptotics
import LeanEval.Chowla.ChowlaDraft.WeightedTwinCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Weighted twin-prime interface

The exact benchmark twin-prime statement follows from weighted degree cancellation, with the saving chosen before the arbitrary nonzero shift.
-/

namespace Submission.ChowlaAndTwinPrimeOverFqT

open _root_.ChowlaAndTwinPrimeOverFqT Submonoid Filter
open scoped Polynomial Asymptotics

variable {p n : ℕ} [Fact p.Prime]

/-- The exact benchmark follows from weighted degree cancellation, with one saving
chosen before the arbitrary nonzero shift. -/
theorem twinPrime_of_weighted_estimate (hq : 1 < p^n)
    (hweighted : ∃ δ > (0 : ℝ), ∀ h : (GaloisField p n)[X], h ≠ 0 →
      (fun d : ℕ => (weightedTwinCount d h : ℝ) -
        𝔖_q h * ((p^n : ℕ) : ℝ)^d) =O[atTop]
          (fun d : ℕ => (((p^n : ℕ) : ℝ)^d) ^ (1-δ))) :
    ∃ ε > (0 : ℝ), ∀ h ≠ 0,
      (fun X : powers (p^n) =>
        Set.ncard {f | ‖f‖ = X ∧ f ∈ primes (GaloisField p n) ∧
          f+h ∈ primes (GaloisField p n)} -
        𝔖_q h * X / Real.logb (p^n) X ^ 2) =O[atTop]
          (fun X : powers (p^n) => (X : ℝ)^(1-ε)) := by
  apply twinPrime_of_degree_estimate hq
  obtain ⟨δ, hδ, hW⟩ := hweighted
  have hqR : (1 : ℝ) < (p^n : ℕ) := by exact_mod_cast hq
  have heps : min δ (1/4 : ℝ) < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨min δ (1/4), lt_min hδ (by norm_num), ?_⟩
  intro h hh
  have hmain := (hW h hh).trans (isBigO_pow_saving_mono hqR (min_le_left δ (1/4)))
  have herr : (fun d : ℕ => (weightedTwinCount d h : ℝ) -
        (d : ℝ)^2 * (twinCount d h : ℝ)) =O[atTop]
      (fun d : ℕ => (((p^n : ℕ) : ℝ)^d)^(1-min δ (1/4))) := by
    apply Asymptotics.IsBigO.trans ?_ (isBigO_proper_power_error hqR heps)
    apply Asymptotics.IsBigO.of_bound'
    filter_upwards [eventually_gt_atTop h.natDegree] with d hd
    have hd' : h.degree < d :=
      lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hd)
    have hb := weightedTwinCount_bounds d h hd'
    rw [card_galoisField_of_one_lt hq] at hb
    have hlo : (d : ℝ)^2 * (twinCount d h : ℝ) ≤ weightedTwinCount d h := by
      exact_mod_cast hb.1
    have hup : (weightedTwinCount d h : ℝ) ≤
        (d : ℝ)^2 * (twinCount d h : ℝ) +
          2*(d : ℝ)^3*((p^n : ℕ) : ℝ)^(d/2) := by
      exact_mod_cast hb.2
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hlo), Real.norm_of_nonneg (by positivity)]
    linarith
  exact isBigO_remove_degree_square hmain herr

end Submission.ChowlaAndTwinPrimeOverFqT
