module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.CharacterDivisorConvolution
open Complex

/-- The actual two-character Dirichlet convolution; Mathlib removes its zero coefficient. -/
noncomputable def positive {a b : ℕ} (A : DirichletCharacter ℂ a)
    (B : DirichletCharacter ℂ b) (s : ℂ) : ℕ → ℂ :=
  LSeries.convolution (fun n => A (n : ZMod a))
    (fun n => B (n : ZMod b) * (n : ℂ)^(1-2*s))

/-- Exact positive divisor formula, valid even at n=0 with its empty divisor set. -/
theorem positive_eq_sum {a b : ℕ} (A : DirichletCharacter ℂ a)
    (B : DirichletCharacter ℂ b) (s : ℂ) (n : ℕ) :
    positive A B s n = ∑ d ∈ n.divisors,
      (d : ℂ)^(1-2*s) * A (n/d : ZMod a) * B (d : ZMod b) := by
  rw [positive, LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal' (fun x y => A (x : ZMod a) * (B (y : ZMod b) * (y : ℂ)^(1-2*s)))]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- The zero coefficient is genuinely zero, independently of every character's value at zero. -/
theorem positive_zero {a b : ℕ} (A : DirichletCharacter ℂ a)
    (B : DirichletCharacter ℂ b) (s : ℂ) : positive A B s 0 = 0 :=
  LSeries.convolution_map_zero _ _

/-- Multiplication of coefficients by a complex power shifts every literal L-series term. -/
theorem term_mul_cpow (f : ℕ → ℂ) (v z : ℂ) (n : ℕ) :
    LSeries.term (fun n => f n * (n : ℂ)^v) z n = LSeries.term f (z-v) n := by
  by_cases hn : n=0
  · simp [hn]
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      div_eq_mul_inv, div_eq_mul_inv, ← cpow_neg, ← cpow_neg, mul_assoc,
      ← cpow_add _ _ hnC]
    congr 2
    ring

/-- The actual shifted character series is absolutely summable in its exact right half-plane. -/
theorem shifted_hasSum {b : ℕ} [NeZero b] (B : DirichletCharacter ℂ b)
    (v z : ℂ) (hz : 1 < (z-v).re) :
    LSeriesHasSum (fun n => B (n : ZMod b) * (n : ℂ)^v) z (B.LFunction (z-v)) := by
  rw [B.LFunction_eq_LSeries hz]
  have h := (B.LSeriesSummable_of_one_lt_re hz).LSeriesHasSum
  change HasSum _ _
  rw [show LSeries.term (fun n => B (n : ZMod b) * (n : ℂ)^v) z =
      LSeries.term (fun n => B (n : ZMod b)) (z-v) from funext (term_mul_cpow _ v z)]
  exact h

/-- Both factors converge absolutely in the stated two-half-plane region. -/
theorem hasSum {a b : ℕ} [NeZero a] [NeZero b] (A : DirichletCharacter ℂ a)
    (B : DirichletCharacter ℂ b) (s z : ℂ) (hz : 1 < z.re)
    (hsz : 1 < (z+2*s-1).re) :
    LSeriesHasSum (positive A B s) z (A.LFunction z * B.LFunction (z+2*s-1)) := by
  have he : z-(1-2*s) = z+2*s-1 := by ring
  have hA : LSeriesHasSum (fun n => A (n : ZMod a)) z (A.LFunction z) := by
    rw [A.LFunction_eq_LSeries hz]
    exact (A.LSeriesSummable_of_one_lt_re hz).LSeriesHasSum
  have hB := shifted_hasSum B (1-2*s) z (by simpa only [he] using hsz)
  rw [he] at hB
  exact hA.convolution hB

/-- Actual absolute convergence of the character divisor series, with no coprimality assumption. -/
theorem summable {a b : ℕ} [NeZero a] [NeZero b] (A : DirichletCharacter ℂ a)
    (B : DirichletCharacter ℂ b) (s z : ℂ) (hz : 1 < z.re)
    (hsz : 1 < (z+2*s-1).re) : LSeriesSummable (positive A B s) z :=
  (hasSum A B s z hz hsz).LSeriesSummable

/-- The genuine Dirichlet series equals the product of Mathlib's continued L-functions. -/
theorem lseries {a b : ℕ} [NeZero a] [NeZero b] (A : DirichletCharacter ℂ a)
    (B : DirichletCharacter ℂ b) (s z : ℂ) (hz : 1 < z.re)
    (hsz : 1 < (z+2*s-1).re) :
    LSeries (positive A B s) z = A.LFunction z * B.LFunction (z+2*s-1) :=
  (hasSum A B s z hz hsz).LSeries_eq
end DirichletWeylBound.CharacterDivisorConvolution
