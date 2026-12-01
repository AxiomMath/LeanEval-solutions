module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.FixedModulusDegree
public import LeanEval.Chowla.ChowlaDraft.OverlapDivisorBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Sharp degree-ratio control required by the published finite-field thresholds. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F]

/-- The affine derivative numerator obeys a maximum, rather than a sum, of the two degrees. -/
theorem natDegree_affineDerivNumerator_le_max (a M v : F[X]) {d : ℕ}
    (hv : v.natDegree≤ d) :
    (affineDerivNumerator a M v).natDegree ≤
      max (d+2*M.natDegree) (a.natDegree+M.natDegree) := by
  apply (natDegree_add_le (M^2*v) (rationalDerivNumerator a M)).trans
  apply max_le_max
  · have h := natDegree_mul_le (p := M^2) (q := v)
    rw [natDegree_pow] at h
    omega
  · exact natDegree_rationalDerivNumerator_le a M

variable {ι : Type*} [Fintype ι]

/-- Linear degree ratios give the sharp combined residual bound, including zero numerators. -/
theorem natDegree_prod_residual_derivativeSupport_le_real_sharp
    (a M : ι → F[X]) (U : F[X]) (d : ℕ) (v : monicDerivativeSet F d) (A H : ℝ)
    (ha : ∀ i, ((a i).natDegree : ℝ) ≤ A*d)
    (hM : ∀ i, ((M i).natDegree : ℝ) ≤ H*d) :
    ((∏ i, derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
      gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i)) U).natDegree : ℝ) ≤
      (Fintype.card ι : ℝ)*max (1+2*H) (A+H)*d := by
  let E (i : ι) := derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
    gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i)) U
  have heach (i : ι) : ((E i).natDegree : ℝ) ≤ max (1+2*H) (A+H)*d := by
    have h := (natDegree_residual_derivativeSupport_le
      (affineDerivNumerator (a i) (M i) v.val) (M i) U).trans
        (natDegree_affineDerivNumerator_le_max (a i) (M i) v.val (natDegree_monicDerivativeSet_le v))
    have hcast : ((E i).natDegree : ℝ) ≤
        max ((d : ℝ)+2*(M i).natDegree) ((a i).natDegree+(M i).natDegree) := by
      exact_mod_cast h
    apply hcast.trans
    apply max_le
    · have htop := mul_le_mul_of_nonneg_right (le_max_left (1+2*H) (A+H)) (Nat.cast_nonneg d)
      nlinarith [hM i]
    · have htop := mul_le_mul_of_nonneg_right (le_max_right (1+2*H) (A+H)) (Nat.cast_nonneg d)
      nlinarith [ha i,hM i]
  calc
    _ ≤ ∑ i, ((E i).natDegree : ℝ) := by
      exact_mod_cast (natDegree_prod_le Finset.univ E)
    _ ≤ ∑ _i : ι, (max (1+2*H) (A+H)*d) := Finset.sum_le_sum (fun i _ => heach i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ChowlaAndTwinPrimeOverFqT
