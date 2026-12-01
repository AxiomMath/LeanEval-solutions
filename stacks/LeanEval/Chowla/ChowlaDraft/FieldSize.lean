module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Field-size consequences

Elementary consequences of the benchmark field-size hypotheses: `1 < p^n` in the twin-prime and Chowla regimes, and the cardinality of `GaloisField p n`.
-/

public section

namespace Submission.ChowlaAndTwinPrimeOverFqT

variable {p n : ℕ} [Fact p.Prime]

/-- The twin-prime field-size hypothesis implies `1 < p^n`. -/
lemma one_lt_fieldSize_of_twin (hq : p ^ n > 685090 * p ^ 2) : 1 < p ^ n := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp2 : 1 ≤ p ^ 2 := one_le_pow₀ (by omega : 1 ≤ p)
  omega

/-- The Chowla field-size hypothesis implies `1 < p^n`. -/
lemma one_lt_fieldSize_of_chowla (k : ℕ) (hk : 1 ≤ k)
    (hq : (p ^ n : ℕ) > (p : ℝ) ^ 2 * (k : ℝ) ^ 2 * Real.exp 1 ^ 2) :
    1 < p ^ n := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (1 : ℝ) ≤ Real.exp 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).le
  have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hp
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk'
  have he2 : (1 : ℝ) ≤ Real.exp 1 ^ 2 := one_le_pow₀ he
  have hprod : (1 : ℝ) ≤ (p : ℝ)^2 * (k : ℝ)^2 * Real.exp 1 ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp2 hk2) he2
  exact_mod_cast hprod.trans_lt hq

omit [Fact p.Prime] in
/-- If `1 < p^n` then the extension degree `n` is nonzero. -/
lemma extensionDegree_ne_zero (hq : 1 < p ^ n) : n ≠ 0 := by
  intro hn
  simp [hn] at hq

/-- The Galois field `GF(p^n)` has `p^n` elements when `1 < p^n`. -/
lemma card_galoisField_of_one_lt (hq : 1 < p ^ n) :
    Nat.card (GaloisField p n) = p ^ n :=
  GaloisField.card p n (extensionDegree_ne_zero hq)

end Submission.ChowlaAndTwinPrimeOverFqT
