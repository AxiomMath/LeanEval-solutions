module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.CharacterFibers
public import LeanEval.Chowla.ChowlaDraft.FixedOverlap
public import LeanEval.Chowla.ChowlaDraft.MonicDerivativeDistribution

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Degree control for the combined residual modulus of fixed affine forms. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F]

/-- The normalized character-fiber modulus is the same canonical support used in overlap algebra. -/
@[simp] theorem derivativeFiberModulus_eq_derivativeSupport (D M : F[X]) :
    derivativeFiberModulus D M = derivativeSupport D M := by
  simp only [derivativeFiberModulus, derivativeSupport, polynomialRadical_normalize]

/-- Expansion matching the raw numerator in the canonical character-fiber formula. -/
theorem affineDerivNumerator_eq_expanded (a M v : F[X]) :
    affineDerivNumerator a M v = M ^ 2 * v + a.derivative * M - a * M.derivative := by
  unfold affineDerivNumerator rationalDerivNumerator
  ring

/-- The two APIs also agree after removal of any further modulus. -/
theorem residual_derivativeFiberModulus_eq (D M U : F[X]) :
    derivativeFiberModulus D M / gcd (derivativeFiberModulus D M) U =
      derivativeSupport D M / gcd (derivativeSupport D M) U := by
  rw [derivativeFiberModulus_eq_derivativeSupport]

/-- Natural degree of a monic-degree derivative label is at most the original degree. -/
theorem natDegree_monicDerivativeSet_le {d : ℕ} (v : monicDerivativeSet F d) :
    v.val.natDegree ≤ d := by
  obtain ⟨f, hf⟩ := v.property
  rw [← hf]
  exact (natDegree_derivative_le f.val).trans (by rw [f.property.2]; omega)

/-- An affine numerator has degree at most the variable degree plus a fixed additive cost. -/
theorem natDegree_affineDerivNumerator_le (a M v : F[X]) {d : ℕ}
    (hv : v.natDegree ≤ d) :
    (affineDerivNumerator a M v).natDegree ≤
      d + (2 * M.natDegree + (rationalDerivNumerator a M).natDegree) := by
  have hm : (M ^ 2 * v).natDegree ≤ 2 * M.natDegree + v.natDegree := by
    have hp : (M ^ 2).natDegree = 2 * M.natDegree := Polynomial.natDegree_pow M 2
    exact (natDegree_mul_le (p := M ^ 2) (q := v)).trans_eq (congrArg (· + v.natDegree) hp)
  exact (natDegree_add_le (M ^ 2 * v) (rationalDerivNumerator a M)).trans
    (max_le (by omega) (by omega))

/-- Zero numerators have trivial support in the radical convention. -/
@[simp] theorem derivativeSupport_zero (M : F[X]) : derivativeSupport (0 : F[X]) M = 1 := by
  simp only [derivativeSupport, polynomialRadical_zero, gcd_one_left, EuclideanDomain.div_one]

/-- Removal of support never increases natural degree, including a zero original numerator. -/
theorem natDegree_residual_derivativeSupport_le (D M U : F[X]) :
    (derivativeSupport D M / gcd (derivativeSupport D M) U).natDegree ≤ D.natDegree := by
  by_cases hD : D = 0
  · subst D
    rw [derivativeSupport_zero, gcd_one_left, EuclideanDomain.div_one, natDegree_one,
      natDegree_zero]
  · apply natDegree_le_of_dvd _ hD
    exact (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left _ _)).trans
      (derivativeSupport_dvd D M)

variable {ι : Type*} [Fintype ι]

/-- An arbitrary common removal modulus leaves combined degree at most `#ι*d` plus fixed data. -/
theorem natDegree_prod_residual_derivativeSupport_le (a M : ι → F[X]) (U v : F[X])
    {d : ℕ} (hv : v.natDegree ≤ d) :
    (∏ i, derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i) /
      gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i)) U).natDegree ≤
      Fintype.card ι * d + ∑ i, (2 * (M i).natDegree +
        (rationalDerivNumerator (a i) (M i)).natDegree) := by
  let E : ι → F[X] := fun i =>
    derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i) /
      gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i)) U
  change (∏ i, E i).natDegree ≤ _
  calc
    _ ≤ ∑ i, (E i).natDegree := natDegree_prod_le Finset.univ E
    _ ≤ ∑ i, (d + (2 * (M i).natDegree +
        (rationalDerivNumerator (a i) (M i)).natDegree)) := by
      apply Finset.sum_le_sum
      intro i _
      exact (natDegree_residual_derivativeSupport_le (affineDerivNumerator (a i) (M i) v) (M i) U).trans
        (natDegree_affineDerivNumerator_le (a i) (M i) v hv)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]

/-- Fixed-overlap residual supports satisfy the same degree bound for every bounded-degree input. -/
theorem natDegree_prod_fixedOverlapResidualSupport_le (a M : ι → F[X]) (v : F[X])
    {d : ℕ} (hv : v.natDegree ≤ d) :
    (∏ i, fixedOverlapResidualSupport a M v i).natDegree ≤
      Fintype.card ι * d + ∑ i, (2 * (M i).natDegree +
        (rationalDerivNumerator (a i) (M i)).natDegree) := by
  unfold fixedOverlapResidualSupport
  exact natDegree_prod_residual_derivativeSupport_le a M (fixedOverlapModulus a M) v hv

/-- The actual monic derivative labels therefore give combined residual degree at most `#ι*d+C`. -/
theorem natDegree_prod_fixedOverlapResidualSupport_monicDerivative_le (a M : ι → F[X])
    {d : ℕ} (v : monicDerivativeSet F d) :
    (∏ i, fixedOverlapResidualSupport a M v.val i).natDegree ≤
      Fintype.card ι * d + ∑ i, (2 * (M i).natDegree +
        (rationalDerivNumerator (a i) (M i)).natDegree) :=
  natDegree_prod_fixedOverlapResidualSupport_le a M v.val (natDegree_monicDerivativeSet_le v)

end ChowlaAndTwinPrimeOverFqT
