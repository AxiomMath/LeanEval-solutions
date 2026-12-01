module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.PolynomialTotient
public import LeanEval.Chowla.ChowlaDraft.SquareRootClasses

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Exact common-factor reduction for noncoprime affine Möbius families. -/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial ChowlaAndTwinPrimeOverFqT Classical

variable {F : Type*} [Field F]

/-- Möbius multiplicativity with the coprimality restriction made explicit. -/
theorem moebius_mul_eq_ite_coprime (A B : F[X]) :
    moebius (A*B) = if IsCoprime A B then moebius A*moebius B else 0 := by
  classical
  by_cases hc : IsCoprime A B
  · rw [ite_eq_left hc]
    exact hc.isRelPrime.moebius_mul
  · rw [ite_eq_right hc]
    apply moebius_of_not_squarefree
    intro hs
    exact hc (IsRelPrime.of_squarefree_mul hs).isCoprime

/-- A common affine factor leaves a principal-character restriction on the primitive family. -/
theorem moebius_affine_common_factor (D a M g : F[X]) :
    moebius (D*a+g*(D*M)) = moebius D*moebius (a+g*M)*
      (1 : MulChar (F[X] ⧸ Ideal.span {D}) ℤ)
        (Ideal.Quotient.mk (Ideal.span {D}) (a+g*M)) := by
  classical
  have he : D*a+g*(D*M)=D*(a+g*M) := by ring
  rw [he, moebius_mul_eq_ite_coprime]
  by_cases hc : IsCoprime D (a+g*M)
  · rw [ite_eq_left hc, MulChar.one_apply
      ((polynomial_quotient_mk_isUnit_iff_isCoprime D (a+g*M)).mpr hc), mul_one]
  · have hu : ¬IsUnit (Ideal.Quotient.mk (Ideal.span {D}) (a+g*M)) := by
      rwa [polynomial_quotient_mk_isUnit_iff_isCoprime]
    rw [ite_eq_right hc, MulChar.map_nonunit _ hu, mul_zero]

/-- A nonsquarefree common factor annihilates the entire affine Möbius family. -/
theorem moebius_affine_eq_zero_of_common_nonsquarefree {D : F[X]}
    (hD : ¬Squarefree D) (a M g : F[X]) :
    moebius (D*a+g*(D*M)) = 0 := by
  rw [moebius_affine_common_factor, moebius_of_not_squarefree hD, zero_mul, zero_mul]

/-- Every monic affine pair has monic common and primitive factors. The primitive
pair is coprime; this assertion does not remove the principal-character restriction. -/
theorem exists_monic_primitive_affine_pair {a M : F[X]} (ha : a.Monic) (hM : M.Monic) :
    ∃ D a₀ M₀ : F[X], D.Monic ∧ a₀.Monic ∧ M₀.Monic ∧ IsCoprime a₀ M₀ ∧
      a=D*a₀ ∧ M=D*M₀ := by
  let D := gcd a M
  have hD : D.Monic := monic_gcd_of_left_ne_zero ha.ne_zero
  have hDa : D*(a/D)=a := EuclideanDomain.mul_div_cancel' hD.ne_zero (gcd_dvd_left a M)
  have hDM : D*(M/D)=M := EuclideanDomain.mul_div_cancel' hD.ne_zero (gcd_dvd_right a M)
  refine ⟨D,a/D,M/D,hD,?_,?_,?_,hDa.symm,hDM.symm⟩
  · exact hD.of_mul_monic_left (hDa.symm ▸ ha)
  · exact hD.of_mul_monic_left (hDM.symm ▸ hM)
  · exact isCoprime_div_gcd_div_gcd hM.ne_zero

end ChowlaAndTwinPrimeOverFqT
