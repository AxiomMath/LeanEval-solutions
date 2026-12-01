module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! The quadratic character is the Frobenius multiplier on a square root. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Classical

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- Raising a square root to the cardinality of the base field multiplies it by the
quadratic character, including the zero square root. -/
theorem pow_card_eq_quadraticChar_mul (hF : ringChar F ≠ 2) {a : F} {x : L}
    (hx : x ^ 2 = algebraMap F L a) :
    x ^ Fintype.card F = (quadraticChar F a : L) * x := by
  have hcard : Fintype.card F = 2 * (Fintype.card F / 2) + 1 := by
    have := FiniteField.odd_card_of_char_ne_two hF
    omega
  have heuler : (quadraticChar F a : L) = (algebraMap F L a) ^ (Fintype.card F / 2) := by
    simpa only [map_intCast, map_pow] using
      congrArg (algebraMap F L) (quadraticChar_eq_pow_of_char_ne_two' hF a)
  calc
    x ^ Fintype.card F = x ^ (2 * (Fintype.card F / 2) + 1) := congrArg (x ^ ·) hcard
    _ = (x ^ 2) ^ (Fintype.card F / 2) * x := by rw [pow_add, pow_mul, pow_one]
    _ = (quadraticChar F a : L) * x := by rw [hx, ← heuler]

/-- Frobenius acts on a square root through the quadratic character. -/
theorem frobenius_eq_quadraticChar_mul [Algebra.IsAlgebraic F L]
    (hF : ringChar F ≠ 2) {a : F} {x : L} (hx : x ^ 2 = algebraMap F L a) :
    FiniteField.frobeniusAlgEquivOfAlgebraic F L x = (quadraticChar F a : L) * x := by
  rw [FiniteField.frobeniusAlgEquivOfAlgebraic_apply]
  exact pow_card_eq_quadraticChar_mul hF hx

omit [Fintype F] in
/-- Equality of two signs can be detected in any field of characteristic different
from two; no injectivity of the full integer-cast map is asserted. -/
theorem int_sign_eq_of_cast_eq (hF : ringChar F ≠ 2) {z : ℤ} (hz : z ^ 2 = 1)
    (u : ℤˣ) (hcast : (z : F) = ((u : ℤ) : F)) : z = (u : ℤ) := by
  rcases sq_eq_one_iff.mp hz with hz | hz
  · rcases Int.units_eq_one_or u with hu | hu
    · simp [hz, hu]
    · have hbad : (1 : F) = -1 := by simpa [hz, hu] using hcast
      exact False.elim ((Ring.neg_one_ne_one_of_char_ne_two hF) hbad.symm)
  · rcases Int.units_eq_one_or u with hu | hu
    · have hbad : (-1 : F) = 1 := by simpa [hz, hu] using hcast
      exact False.elim ((Ring.neg_one_ne_one_of_char_ne_two hF) hbad)
    · simp [hz, hu]

/-- A nonzero square root identifies its integer Frobenius sign with the quadratic
character of its square. -/
theorem quadraticChar_eq_of_frobenius_eq_mul [Algebra.IsAlgebraic F L]
    (hF : ringChar F ≠ 2) {a : F} {x : L} (hx : x ^ 2 = algebraMap F L a)
    (hx0 : x ≠ 0) (u : ℤˣ)
    (hu : FiniteField.frobeniusAlgEquivOfAlgebraic F L x = ((u : ℤ) : L) * x) :
    quadraticChar F a = (u : ℤ) := by
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, map_zero] at hx
    exact (pow_ne_zero 2 hx0) hx
  have hc : (quadraticChar F a : L) = ((u : ℤ) : L) :=
    mul_right_cancel₀ hx0 ((frobenius_eq_quadraticChar_mul hF hx).symm.trans hu)
  have hcF : (quadraticChar F a : F) = ((u : ℤ) : F) := by
    apply (algebraMap F L).injective
    simpa only [map_intCast] using hc
  exact int_sign_eq_of_cast_eq hF (quadraticChar_sq_one ha) u hcF

/-- Scalar-action form matching the discriminant square-root transformation law. -/
theorem quadraticChar_eq_of_frobenius_eq_smul [Algebra.IsAlgebraic F L]
    (hF : ringChar F ≠ 2) {a : F} {x : L} (hx : x ^ 2 = algebraMap F L a)
    (hx0 : x ≠ 0) (u : ℤˣ)
    (hu : FiniteField.frobeniusAlgEquivOfAlgebraic F L x = u • x) :
    quadraticChar F a = (u : ℤ) := by
  apply quadraticChar_eq_of_frobenius_eq_mul hF hx hx0 u
  simpa only [Units.smul_def, zsmul_eq_mul] using hu

end ChowlaAndTwinPrimeOverFqT
