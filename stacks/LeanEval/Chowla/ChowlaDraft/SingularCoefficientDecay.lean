import Mathlib
import LeanEval.Chowla.ChowlaDraft.WeightedCoefficientDecay
import LeanEval.Chowla.ChowlaDraft.WeightedCoefficientSummability

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Exponential decay of regularized singular-series coefficients and weighted raw sums. -/

namespace ChowlaAndTwinPrimeOverFqT

open Filter Asymptotics
open scoped Polynomial BigOperators

variable {F : Type*} [Field F] [Finite F]

/-- The field cardinality exceeds one (real-valued). -/
private theorem coefficient_one_lt_card : (1 : ℝ)< Nat.card F := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.one_lt_card (α := F)

/-- For each exponent below one, the regularized degree coefficients decay with that exponent. -/
theorem regularizedMobiusTotientCoefficient_decay {h : F[X]} (hh : h≠0)
    {α : ℝ} (hα : α<1) :
    ∃ C : ℝ, 0< C ∧ ∀ n : ℕ, ‖regularizedMobiusTotientCoefficient h n‖ ≤
      C*(Nat.card F : ℝ)^(-α*(n : ℝ)) := by
  have hq := coefficient_one_lt_card (F := F)
  exact exists_rpow_coefficient_bound (regularizedMobiusTotientCoefficient h)
    (zero_lt_one.trans hq)
    (summable_weighted_norm_regularizedMobiusTotientCoefficient hh
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_lt_self_of_one_lt hq hα))

/-- The unweighted regularized coefficients are absolutely summable. -/
theorem summable_regularizedMobiusTotientCoefficient {h : F[X]} (hh : h≠0) :
    Summable (regularizedMobiusTotientCoefficient h) := by
  simpa using summable_weighted_regularizedMobiusTotientCoefficient hh
    (z := 1) zero_le_one (coefficient_one_lt_card (F := F))

/-- The weighted raw partial sums converge exponentially to the negative regularized sum.
Identifying the latter with the frozen singular series is a separate Euler-product identity. -/
theorem weighted_rawMobiusTotientCoefficient_isLittleO {h : F[X]} (hh : h≠0)
    {β : ℝ} (hβ : 0<β) (hβ1 : β<1) :
    (fun N : ℕ => (∑ n ∈ Finset.range (N+1), (n : ℝ)*rawMobiusTotientCoefficient h n) +
      ∑' n, regularizedMobiusTotientCoefficient h n) =o[atTop]
      (fun N : ℕ => (Nat.card F : ℝ)^(-β*(N : ℝ))) := by
  let α : ℝ := (β+1)/2
  obtain ⟨C, _, hC⟩ := regularizedMobiusTotientCoefficient_decay hh
    (α := α) (by dsimp [α]; linarith)
  exact weighted_difference_error_isLittleO (rawMobiusTotientCoefficient h)
    (regularizedMobiusTotientCoefficient h)
    (fun n => (regularizedMobiusTotientCoefficient_succ_sub h n).symm)
    (coefficient_one_lt_card (F := F)) (by dsimp [α]; linarith)
    (by dsimp [α]; linarith) hC

end ChowlaAndTwinPrimeOverFqT
