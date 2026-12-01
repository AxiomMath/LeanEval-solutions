import Mathlib
import LeanEval.Chowla.ChallengeDeps
import LeanEval.Chowla.ChowlaDraft.CutoffReindex
import LeanEval.Chowla.ChowlaDraft.Definitions
import LeanEval.Chowla.ChowlaDraft.FieldSize
import LeanEval.Chowla.ChowlaDraft.FiniteCounting
import LeanEval.Chowla.ChowlaDraft.GeometricShells

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Interface for the Chowla endpoint

Passes from degree-wise cancellation of Möbius correlations to the little-o statement at the frozen real norm cutoff (`monicBounded_isLittleO_of_degree`, `chowla_of_degree_estimate`).
-/

section

namespace Submission.ChowlaAndTwinPrimeOverFqT

open _root_.ChowlaAndTwinPrimeOverFqT UniqueFactorizationMonoid Filter
open scoped Polynomial Asymptotics

variable {F : Type*} [Field F] [Finite F]

/-- Degree-wise cancellation implies cancellation at the frozen real norm cutoff. -/
theorem monicBounded_isLittleO_of_degree {E : Type*} [NormedAddCommGroup E]
    (a : F[X] → E)
    (ha : (fun d : ℕ => ∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d}, a f)
      =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d)) :
    (fun X : ℝ => ∑' f : monicBounded F X, a f) =o[atTop] id := by
  have hq : (1 : ℝ) < Nat.card F := by
    let := Fintype.ofFinite F
    exact_mod_cast (show 1 < Nat.card F by
      simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := F)))
  have hs := isLittleO_sum_range_nat_floor_logb hq ha
  apply hs.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  exact (tsum_monicBounded_eq_sum_range
    (pow_nat_floor_logb_le hq hX)
    (lt_pow_nat_floor_logb_add_one hq (zero_lt_one.trans_le hX)) a).symm

variable {p n : ℕ} [Fact p.Prime]

/-- The precise remaining degree-wise hypothesis for the frozen Chowla endpoint. -/
theorem chowla_of_degree_estimate (hq : 1 < p^n) {k : ℕ}
    (h : Fin k → (GaloisField p n)[X])
    (hdegree : degreeCorrelation h =o[atTop]
      (fun d : ℕ => (((p^n : ℕ) : ℝ)^d))) :
    (fun X : ℝ => ∑' f : monicBounded (GaloisField p n) X,
      ∏ i, moebius (f + h i)) =o[atTop] id := by
  apply monicBounded_isLittleO_of_degree (fun f => ∏ i, moebius (f + h i))
  simpa only [degreeCorrelation, card_galoisField_of_one_lt hq] using! hdegree

end Submission.ChowlaAndTwinPrimeOverFqT
