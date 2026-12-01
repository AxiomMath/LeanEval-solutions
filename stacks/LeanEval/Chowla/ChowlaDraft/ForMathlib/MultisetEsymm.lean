module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Coefficients of `∏ (1 - a X)`
-/

@[expose] public section

open Polynomial

namespace Multiset

variable {R : Type*} [CommRing R]

/-- The coefficients of `∏ (1 - a X)` are signed elementary symmetric functions.
TODO(upstream): general, missing from Mathlib. -/
theorem coeff_prod_one_sub_C_mul_X (s : Multiset R) (j : ℕ) :
    ((s.map fun a => (1 - C a * X : R[X])).prod).coeff j = (-1) ^ j * s.esymm j := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp [Multiset.esymm, Multiset.powersetCard_zero_left]
    | succ j =>
      rw [Multiset.map_zero, Multiset.prod_zero, coeff_one, Multiset.esymm,
        Multiset.powersetCard_eq_empty _ (by simp)]
      simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hmul : (1 - C a * X : R[X]) * (s.map fun a => (1 - C a * X : R[X])).prod =
        (s.map fun a => (1 - C a * X : R[X])).prod -
          C a * (X * (s.map fun a => (1 - C a * X : R[X])).prod) := by
      ring
    rw [hmul]
    cases j with
    | zero => simp [ih, Multiset.esymm, Multiset.powersetCard_zero_left]
    | succ j =>
      rw [coeff_sub, coeff_C_mul, coeff_X_mul, ih, ih]
      have : (a ::ₘ s).esymm (j + 1) = s.esymm (j + 1) + a * s.esymm j := by
        simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.sum_map_mul_left]
      rw [this]
      ring

end Multiset
