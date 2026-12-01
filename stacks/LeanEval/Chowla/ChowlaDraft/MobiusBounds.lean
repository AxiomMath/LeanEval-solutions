import Mathlib
import LeanEval.Chowla.ChowlaDraft.Definitions
import LeanEval.Chowla.ChowlaDraft.FiniteCounting

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Elementary bounds for Möbius sums

Trivial bounds `|μ| ≤ 1` for the Möbius function, its products and norms, and the resulting bound on degree correlations of Möbius values of polynomials.
-/

section

namespace Submission.ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial

/-- The Möbius function takes values of absolute value at most `1`. -/
lemma abs_moebius_le_one {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] (f : R) : |moebius f| ≤ 1 := by
  classical
  unfold moebius
  split_ifs <;> simp [abs_pow]

/-- The norm of the Möbius function is at most `1`. -/
lemma norm_moebius_le_one {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] (f : R) : ‖moebius f‖ ≤ 1 := by
  rw [Int.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast abs_moebius_le_one f

/-- A finite product of Möbius values has norm at most `1`. -/
lemma norm_prod_moebius_le_one {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] {k : ℕ} (f : Fin k → R) :
    ‖∏ i, moebius (f i)‖ ≤ 1 := by
  calc
    ‖∏ i, moebius (f i)‖ = ∏ i, ‖moebius (f i)‖ := norm_prod _ _
    _ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_moebius_le_one _)

variable {F : Type*} [Field F] [Finite F]

/-- The degree-`d` Möbius correlation of `k` polynomials is bounded in norm by `q^d`, the number of monic polynomials of degree `d`. -/
lemma norm_degreeCorrelation_le {k : ℕ} (h : Fin k → F[X]) (d : ℕ) :
    ‖degreeCorrelation h d‖ ≤ (Nat.card F : ℝ)^d := by
  classical
  let := Fintype.ofFinite {f : F[X] // f.Monic ∧ f.natDegree = d}
  unfold degreeCorrelation
  rw [tsum_fintype]
  calc
    ‖∑ f : {f : F[X] // f.Monic ∧ f.natDegree = d},
        ∏ i, moebius ((f : F[X])+h i)‖
      ≤ ∑ f : {f : F[X] // f.Monic ∧ f.natDegree = d}, (1 : ℝ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => norm_prod_moebius_le_one _)
    _ = (Nat.card F : ℝ)^d := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [← Nat.card_eq_fintype_card, _root_.ChowlaAndTwinPrimeOverFqT.card_monic_natDegree,
        Nat.cast_pow]

end Submission.ChowlaAndTwinPrimeOverFqT
