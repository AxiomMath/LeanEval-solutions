module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DerivativeOverlap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! A single fixed modulus absorbs all overlap between a fixed finite family of affine forms. -/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F]

/-- A squarefree divisor of a nonzero polynomial already divides its full radical. -/
theorem squarefree_dvd_polynomialRadical_of_dvd {D Q : F[X]} (hD : Squarefree D)
    (hQ : Q ≠ 0) (hd : D ∣ Q) : D ∣ polynomialRadical Q := by
  have hnodup := (squarefree_iff_nodup_normalizedFactors hD.ne_zero).mp hD
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hD.ne_zero hQ).mp hd
  apply (dvd_iff_normalizedFactors_le_normalizedFactors hD.ne_zero
    (monic_polynomialRadical Q).ne_zero).mpr
  rw [normalizedFactors_polynomialRadical, Multiset.le_iff_subset hnodup]
  intro P hP
  exact Multiset.mem_toFinset.mpr (Multiset.subset_of_le hle hP)

variable {ι : Type*} [Fintype ι]

/-- Product of all cross numerators over distinct ordered index pairs. -/
noncomputable def fixedCrossProduct (a M : ι → F[X]) : F[X] :=
  ∏ ij ∈ Finset.univ.filter (fun ij : ι × ι => ij.1 ≠ ij.2),
    derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2)

/-- One fixed squarefree modulus for all derivative fibers of the affine data. -/
noncomputable def fixedOverlapModulus (a M : ι → F[X]) : F[X] :=
  polynomialRadical (fixedCrossProduct a M)

/-- Nonzero pairwise crosses give a nonzero fixed product, including empty/singleton families. -/
theorem fixedCrossProduct_ne_zero (a M : ι → F[X])
    (hcross : ∀ i j, i ≠ j → derivativeCrossNumerator (a i) (M i) (a j) (M j) ≠ 0) :
    fixedCrossProduct a M ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro ij hij
  exact hcross ij.1 ij.2 (Finset.mem_filter.mp hij).2

/-- Each cross numerator divides the fixed product. -/
theorem derivativeCrossNumerator_dvd_fixedCrossProduct (a M : ι → F[X])
    {i j : ι} (hij : i ≠ j) :
    derivativeCrossNumerator (a i) (M i) (a j) (M j) ∣ fixedCrossProduct a M := by
  apply Finset.dvd_prod_of_mem
    (fun ij : ι × ι => derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2))
    (a := (i,j)) (s := Finset.univ.filter (fun ij : ι × ι => ij.1 ≠ ij.2))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩

/-- The fixed overlap modulus is always monic. -/
theorem monic_fixedOverlapModulus (a M : ι → F[X]) : (fixedOverlapModulus a M).Monic :=
  monic_polynomialRadical _

/-- The fixed overlap modulus is squarefree. -/
theorem squarefree_fixedOverlapModulus (a M : ι → F[X]) : Squarefree (fixedOverlapModulus a M) :=
  squarefree_polynomialRadical _

/-- Every pairwise support overlap in every derivative fiber divides the same fixed modulus. -/
theorem derivativeSupport_gcd_dvd_fixedOverlapModulus (a M : ι → F[X])
    (hcross : ∀ i j, i ≠ j → derivativeCrossNumerator (a i) (M i) (a j) (M j) ≠ 0)
    (v : F[X]) {i j : ι} (hij : i ≠ j) :
    gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i))
      (derivativeSupport (affineDerivNumerator (a j) (M j) v) (M j)) ∣
        fixedOverlapModulus a M := by
  apply squarefree_dvd_polynomialRadical_of_dvd
    ((squarefree_derivativeSupport _ _).gcd_left _) (fixedCrossProduct_ne_zero a M hcross)
  exact (derivativeSupport_gcd_dvd_cross _ _ _ _ _).trans
    (derivativeCrossNumerator_dvd_fixedCrossProduct a M hij)

/-- Support of a derivative character after removing the fixed overlap modulus. -/
noncomputable def fixedOverlapResidualSupport (a M : ι → F[X]) (v : F[X]) (i : ι) : F[X] :=
  derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i) /
    gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i)) (fixedOverlapModulus a M)

/-- Residual support is a divisor of the original derivative support. -/
theorem fixedOverlapResidualSupport_dvd (a M : ι → F[X]) (v : F[X]) (i : ι) :
    fixedOverlapResidualSupport a M v i ∣
      derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i) :=
  EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left _ _)

/-- Residual supports remain monic. -/
theorem monic_fixedOverlapResidualSupport (a M : ι → F[X]) (v : F[X]) (i : ι) :
    (fixedOverlapResidualSupport a M v i).Monic :=
  monic_div_gcd (monic_derivativeSupport _ _)

/-- Residual supports remain squarefree. -/
theorem squarefree_fixedOverlapResidualSupport (a M : ι → F[X]) (v : F[X]) (i : ι) :
    Squarefree (fixedOverlapResidualSupport a M v i) :=
  squarefree_div_gcd (squarefree_derivativeSupport _ _)

/-- Removing the fixed overlap modulus leaves a support coprime to it. -/
theorem isCoprime_fixedOverlapResidualSupport_fixed (a M : ι → F[X]) (v : F[X]) (i : ι) :
    IsCoprime (fixedOverlapResidualSupport a M v i) (fixedOverlapModulus a M) :=
  isCoprime_div_gcd_of_squarefree (monic_derivativeSupport _ _).ne_zero
    (squarefree_derivativeSupport _ _)

/-- Residual supports are still coprime to their original affine moduli. -/
theorem isCoprime_fixedOverlapResidualSupport_modulus (a M : ι → F[X]) (v : F[X]) (i : ι) :
    IsCoprime (fixedOverlapResidualSupport a M v i) (M i) :=
  (isCoprime_derivativeSupport _ _).of_isCoprime_of_dvd_left
    (fixedOverlapResidualSupport_dvd a M v i)

/-- All remaining supports are pairwise coprime, uniformly over the derivative parameter. -/
theorem pairwise_isCoprime_fixedOverlapResidualSupport (a M : ι → F[X])
    (hcross : ∀ i j, i ≠ j → derivativeCrossNumerator (a i) (M i) (a j) (M j) ≠ 0)
    (v : F[X]) : Pairwise (fun i j =>
      IsCoprime (fixedOverlapResidualSupport a M v i) (fixedOverlapResidualSupport a M v j)) := by
  intro i j hij
  exact isCoprime_residual_moduli (squarefree_derivativeSupport _ _)
    (derivativeSupport_gcd_dvd_fixedOverlapModulus a M hcross v hij)

/-- For a common modulus, cross numerators factor into its square and the derivative difference. -/
theorem derivativeCrossNumerator_same_modulus (ai aj P : F[X]) :
    derivativeCrossNumerator ai P aj P =
      P ^ 2 * (rationalDerivNumerator ai P - rationalDerivNumerator aj P) := by
  unfold derivativeCrossNumerator
  ring

omit [Fintype ι] in
/-- Distinct rational derivative numerators give nonzero crosses for a common nonzero modulus. -/
theorem derivativeCrossNumerator_ne_zero_of_common_modulus {a : ι → F[X]} {P : F[X]}
    (hP : P ≠ 0) (ha : Function.Injective (fun i => rationalDerivNumerator (a i) P))
    {i j : ι} (hij : i ≠ j) : derivativeCrossNumerator (a i) P (a j) P ≠ 0 := by
  rw [derivativeCrossNumerator_same_modulus]
  exact mul_ne_zero (pow_ne_zero 2 hP) (sub_ne_zero.mpr (ha.ne hij))

/-- The common-modulus fixed affine hypotheses therefore supply a nonzero overlap product. -/
theorem fixedCrossProduct_common_modulus_ne_zero {a : ι → F[X]} {P : F[X]}
    (hP : P ≠ 0) (ha : Function.Injective (fun i => rationalDerivNumerator (a i) P)) :
    fixedCrossProduct a (fun _ => P) ≠ 0 :=
  fixedCrossProduct_ne_zero a (fun _ => P) (fun _ _ hij =>
    derivativeCrossNumerator_ne_zero_of_common_modulus hP ha hij)

end ChowlaAndTwinPrimeOverFqT
