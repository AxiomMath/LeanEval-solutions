import Mathlib
import LeanEval.Chowla.ChowlaDraft.PrimitiveTwin
import LeanEval.Chowla.ChowlaDraft.PrimitiveChowla
import LeanEval.Chowla.ChowlaDraft.SingleChowla
import LeanEval.Chowla.ChowlaDraft.ShortInterval.Statement

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The main theorems of Sawin–Shusterman over `𝔽_q[T]`

Theorems 1.1 (twin primes with power saving) and 1.3 (Chowla) of W. Sawin and M. Shusterman,
*On the Chowla and twin primes conjectures over `𝔽_q[T]`*, Ann. of Math. 196 (2022), in the form of the
LeanEval statements, deduced from the reduction `theorem_1_1_of_primitive` / `theorem_1_3_of_primitive`
(ported from an earlier attempt) and the short-interval bound `primitiveQuadraticShortBound`.
-/

section

namespace ChowlaDraft

open ChowlaAndTwinPrimeOverFqT Polynomial Submonoid UniqueFactorizationMonoid
open scoped Asymptotics

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

noncomputable local instance mainFintype : Fintype (GaloisField p n) := Fintype.ofFinite _

/-- The Galois field `GaloisField p n` of odd characteristic `p` has characteristic different from `2`. -/
theorem ringChar_galoisField_ne_two (hp : Odd p) : ringChar (GaloisField p n) ≠ 2 := by
  rw [ringChar.eq (GaloisField p n) p]
  rintro rfl
  exact (Nat.not_even_iff_odd.mpr hp) even_two

/-- Theorem 1.1 of Sawin–Shusterman, in the LeanEval form. -/
theorem theorem_1_1 (hp : Odd p) (hq : p ^ n > 685090 * p ^ 2) :
    ∃ ε > (0 : ℝ), ∀ h ≠ 0,
      (fun X : powers (p ^ n) ↦ Set.ncard {f | ‖f‖ = X ∧ f ∈ primes (GaloisField p n) ∧
        f + h ∈ primes (GaloisField p n)} - 𝔖_q h * X / (Real.logb (p ^ n) X) ^ 2) =O[Filter.atTop]
        (fun X : powers (p ^ n) ↦ (X : ℝ) ^ (1 - ε)) :=
  theorem_1_1_of_primitive (by nlinarith [Real.sqrt_nonneg (Nat.card (GaloisField p n) : ℝ)])
    (primitiveQuadraticShortBound _ (ringChar_galoisField_ne_two hp)) hp hq

/-- Theorem 1.3 of Sawin–Shusterman, in the LeanEval form. -/
theorem theorem_1_3 (hp : Odd p) (k : ℕ) (hk : k ≥ 1)
    (hq : p ^ n > p ^ 2 * k ^ 2 * Real.exp 1 ^ 2)
    (h : Fin k → (GaloisField p n)[X]) (h_distinct : Function.Injective h) :
    (fun X : ℝ ↦ ∑' f : monicBounded (GaloisField p n) X, ∏ i, moebius (f + h i)) =o[Filter.atTop] id :=
  theorem_1_3_of_primitive (by nlinarith [Real.sqrt_nonneg (Nat.card (GaloisField p n) : ℝ)])
    (primitiveQuadraticShortBound _ (ringChar_galoisField_ne_two hp)) hp k hk
    (by simpa only [Nat.cast_pow] using hq) h h_distinct

end ChowlaDraft
