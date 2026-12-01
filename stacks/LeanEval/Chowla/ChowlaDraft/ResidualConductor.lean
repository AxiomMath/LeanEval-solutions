module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.AffineCharacterZero

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Residual conductor of iterated affine characters

Properties of the iterated affine residual character modulo a squarefree monic `R`: it agrees on residues congruent to 1 and, if trivial, forces the odd radical to divide; hence it differs from the radical Jacobi character.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F] {R : F[X]}

/-- On polynomials congruent to one modulo the removed multiplier, restriction
preserves the original character value, including values at nonunits. -/
theorem affineResidualCharacter_mk_eq_of_dvd_sub_one (hR : R.Monic)
    (hs : Squarefree R) (M : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {R}) ℤ)
    (f : F[X]) (hf : M ∣ f-1) :
    χ (Ideal.Quotient.mk (Ideal.span {R}) f) =
      affineResidualCharacter hR hs M χ
        (Ideal.Quotient.mk (Ideal.span {R / gcd R M}) f) := by
  have hG : Ideal.Quotient.mk (Ideal.span {gcd R M}) f = 1 := by
    have hz := (Ideal.Quotient.eq_zero_iff_dvd (gcd R M) (f-1)).mpr
      ((gcd_dvd_right R M).trans hf)
    simpa only [map_sub, map_one, sub_eq_zero] using hz
  rw [← affineProductCharacter_mk hR M χ f,
    polynomialCharacterCRT_eval (affine_gcd_isCoprime hR hs M), hG, map_one, one_mul]
  rfl

/-- The canonical character obtained by first removing `M` and then removing `U`. -/
noncomputable def iteratedAffineResidualCharacter (hR : R.Monic) (hs : Squarefree R)
    (M U : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {R}) ℤ) :
    MulChar (F[X] ⧸ Ideal.span {(R / gcd R M) / gcd (R / gcd R M) U}) ℤ :=
  affineResidualCharacter (monic_div_gcd hR) (squarefree_div_gcd hs) U
    (affineResidualCharacter hR hs M χ)

/-- Two restrictions preserve values on polynomials congruent to one modulo the
product of the two removed multipliers. -/
theorem iteratedAffineResidualCharacter_mk_eq_of_dvd_sub_one (hR : R.Monic)
    (hs : Squarefree R) (M U : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {R}) ℤ)
    (f : F[X]) (hf : M*U ∣ f-1) :
    χ (Ideal.Quotient.mk (Ideal.span {R}) f) =
      iteratedAffineResidualCharacter hR hs M U χ
        (Ideal.Quotient.mk (Ideal.span {(R / gcd R M) / gcd (R / gcd R M) U}) f) := by
  calc
    χ (Ideal.Quotient.mk (Ideal.span {R}) f) =
        affineResidualCharacter hR hs M χ
          (Ideal.Quotient.mk (Ideal.span {R / gcd R M}) f) :=
      affineResidualCharacter_mk_eq_of_dvd_sub_one hR hs M χ f
        ((dvd_mul_right M U).trans hf)
    _ = _ := affineResidualCharacter_mk_eq_of_dvd_sub_one
      (monic_div_gcd hR) (squarefree_div_gcd hs) U
      (affineResidualCharacter hR hs M χ) f ((dvd_mul_left U M).trans hf)

/-- If the twice-restricted character is principal, the original character is one
on all units congruent to one modulo the removed product. -/
theorem iteratedAffineResidualCharacter_eq_one_imp_trivial (hR : R.Monic)
    (hs : Squarefree R) (M U : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {R}) ℤ)
    (hχ : iteratedAffineResidualCharacter hR hs M U χ = 1)
    (f : F[X]) (hf : IsCoprime R f) (hcong : M*U ∣ f-1) :
    χ (Ideal.Quotient.mk (Ideal.span {R}) f) = 1 := by
  rw [iteratedAffineResidualCharacter_mk_eq_of_dvd_sub_one hR hs M U χ f hcong, hχ]
  apply MulChar.one_apply
  apply isUnit_quotient_mk_of_isCoprime
  have hdiv : (R / gcd R M) / gcd (R / gcd R M) U ∣ R :=
    (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left (R / gcd R M) U)).trans
      (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left R M))
  obtain ⟨k, hk⟩ := hdiv
  rw [hk] at hf
  exact hf.of_mul_left_left

variable [Fintype F] {D : F[X]}

/-- Principality after two factor removals forces every odd Jacobi factor into the
product of the removed multipliers. No coprimality or nonzero assumptions on them are needed. -/
theorem oddRadical_dvd_mul_of_iteratedAffineResidualCharacter_eq_one
    (hF : ringChar F ≠ 2) (hD : D.Monic) (M U : F[X])
    (hχ : iteratedAffineResidualCharacter (monic_polynomialRadical D)
      (squarefree_polynomialRadical D) M U (radicalJacobi hD) = 1) :
    oddRadical D ∣ M*U := by
  apply (oddRadical_dvd_iff_jacobiSymbol_eq_one hF hD).mpr
  intro f hf hcong
  rw [← radicalJacobi_mk hD f]
  exact iteratedAffineResidualCharacter_eq_one_imp_trivial
    (monic_polynomialRadical D) (squarefree_polynomialRadical D) M U
    (radicalJacobi hD) hχ f ((isCoprime_polynomialRadical_iff hD f).mpr hf) hcong

/-- An odd factor outside the removed product guarantees that the twice-restricted
Jacobi character is nonprincipal. -/
theorem iteratedAffineResidualCharacter_radicalJacobi_ne_one
    (hF : ringChar F ≠ 2) (hD : D.Monic) (M U : F[X])
    (h : ¬ oddRadical D ∣ M*U) :
    iteratedAffineResidualCharacter (monic_polynomialRadical D)
      (squarefree_polynomialRadical D) M U (radicalJacobi hD) ≠ 1 :=
  fun hχ => h (oddRadical_dvd_mul_of_iteratedAffineResidualCharacter_eq_one hF hD M U hχ)

end ChowlaAndTwinPrimeOverFqT
