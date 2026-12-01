module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.PolynomialCharacterCRT
public import LeanEval.Chowla.ChowlaDraft.PolynomialRadical
public import LeanEval.Chowla.ChowlaDraft.PolynomialTotient

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Retaining principal common-factor restrictions by enlarging the character modulus. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F]

/-- Adjoin a principal character on a coprime modulus. -/
noncomputable def principalCharacterInflationOfCoprime {E H : F[X]}
    (hEH : IsCoprime E H) (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) :
    MulChar (F[X] ⧸ Ideal.span {E*H}) ℤ :=
  (polynomialCharacterCRT hEH).symm (χ, 1)

/-- The enlarged character retains its principal factor at all residue classes. -/
theorem principalCharacterInflationOfCoprime_eval {E H : F[X]}
    (hEH : IsCoprime E H) (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (f : F[X]) :
    principalCharacterInflationOfCoprime hEH χ
        (Ideal.Quotient.mk (Ideal.span {E*H}) f) =
      χ (Ideal.Quotient.mk (Ideal.span {E}) f) *
        (1 : MulChar (F[X] ⧸ Ideal.span {H}) ℤ)
          (Ideal.Quotient.mk (Ideal.span {H}) f) := by
  rw [polynomialCharacterCRT_eval hEH]
  simp only [principalCharacterInflationOfCoprime, MulEquiv.apply_symm_apply]

/-- Adjoining a principal coprime factor preserves quadraticity. -/
theorem principalCharacterInflationOfCoprime_isQuadratic {E H : F[X]}
    (hEH : IsCoprime E H) (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ)
    (hχ : χ.IsQuadratic) : (principalCharacterInflationOfCoprime hEH χ).IsQuadratic := by
  rw [polynomialCharacterCRT_isQuadratic_iff hEH]
  simp only [principalCharacterInflationOfCoprime, MulEquiv.apply_symm_apply]
  exact ⟨hχ, MulChar.isQuadratic_iff_sq_eq_one.mpr (one_pow 2)⟩

/-- The enlarged character is principal exactly when the original character is. -/
theorem principalCharacterInflationOfCoprime_eq_one_iff {E H : F[X]}
    (hEH : IsCoprime E H) (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) :
    principalCharacterInflationOfCoprime hEH χ = 1 ↔ χ = 1 := by
  rw [polynomialCharacterCRT_eq_one_iff hEH]
  simp only [principalCharacterInflationOfCoprime, MulEquiv.apply_symm_apply, and_true]

/-- Common factors already visible to the original character can be removed from
its additional principal restriction, including when the original value is zero. -/
theorem principalCharacterInflationOfCoprime_eval_of_factors {D E G H : F[X]}
    (hEH : IsCoprime E H) (hD : D = G*H) (hGE : G ∣ E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (f : F[X]) :
    principalCharacterInflationOfCoprime hEH χ
        (Ideal.Quotient.mk (Ideal.span {E*H}) f) =
      χ (Ideal.Quotient.mk (Ideal.span {E}) f) *
        (1 : MulChar (F[X] ⧸ Ideal.span {D}) ℤ)
          (Ideal.Quotient.mk (Ideal.span {D}) f) := by
  rw [principalCharacterInflationOfCoprime_eval]
  by_cases hEf : IsCoprime E f
  · have hGf : IsCoprime G f := by
      obtain ⟨k, hk⟩ := hGE
      rw [hk] at hEf
      exact hEf.of_mul_left_left
    have hDf : IsCoprime D f ↔ IsCoprime H f := by
      rw [hD, IsCoprime.mul_left_iff, and_iff_right hGf]
    by_cases hHf : IsCoprime H f
    · rw [MulChar.one_apply ((polynomial_quotient_mk_isUnit_iff_isCoprime H f).mpr hHf),
        MulChar.one_apply ((polynomial_quotient_mk_isUnit_iff_isCoprime D f).mpr
          (hDf.mpr hHf))]
    · have hHu : ¬IsUnit (Ideal.Quotient.mk (Ideal.span {H}) f) := by
        rwa [polynomial_quotient_mk_isUnit_iff_isCoprime]
      have hDu : ¬IsUnit (Ideal.Quotient.mk (Ideal.span {D}) f) := by
        rwa [polynomial_quotient_mk_isUnit_iff_isCoprime, hDf]
      rw [MulChar.map_nonunit _ hHu, MulChar.map_nonunit _ hDu]
  · have hEu : ¬IsUnit (Ideal.Quotient.mk (Ideal.span {E}) f) := by
      rwa [polynomial_quotient_mk_isUnit_iff_isCoprime]
    rw [MulChar.map_nonunit χ hEu, zero_mul, zero_mul]

/-- The canonical squarefree enlargement retaining a principal restriction modulo `D`. -/
noncomputable def principalCharacterInflation {D : F[X]} (hD : D.Monic)
    (hsD : Squarefree D) (E : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) :
    MulChar (F[X] ⧸ Ideal.span {E*(D / gcd D E)}) ℤ :=
  principalCharacterInflationOfCoprime
    (isCoprime_div_gcd_of_squarefree hD.ne_zero hsD).symm χ

/-- The canonical enlargement exactly absorbs the original principal restriction. -/
theorem principalCharacterInflation_eval {D : F[X]} (hD : D.Monic)
    (hsD : Squarefree D) (E : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ)
    (f : F[X]) :
    principalCharacterInflation hD hsD E χ
        (Ideal.Quotient.mk (Ideal.span {E*(D / gcd D E)}) f) =
      χ (Ideal.Quotient.mk (Ideal.span {E}) f) *
        (1 : MulChar (F[X] ⧸ Ideal.span {D}) ℤ)
          (Ideal.Quotient.mk (Ideal.span {D}) f) := by
  apply principalCharacterInflationOfCoprime_eval_of_factors
  · exact (EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_left hD.ne_zero)
      (gcd_dvd_left D E)).symm
  · exact gcd_dvd_right D E

/-- Canonical inflation preserves quadraticity and nonprincipality. -/
theorem principalCharacterInflation_quadratic_nonprincipal {D : F[X]} (hD : D.Monic)
    (hsD : Squarefree D) (E : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ)
    (hχ : χ.IsQuadratic) (hne : χ ≠ 1) :
    (principalCharacterInflation hD hsD E χ).IsQuadratic ∧
      principalCharacterInflation hD hsD E χ ≠ 1 := by
  constructor
  · exact principalCharacterInflationOfCoprime_isQuadratic _ χ hχ
  · exact fun h ↦ hne ((principalCharacterInflationOfCoprime_eq_one_iff _ χ).mp h)

/-- The canonical extra factor and enlarged modulus are monic and squarefree;
the enlargement costs at most the degree of the principal restriction. -/
theorem principalCharacterInflation_modulus_properties {D E : F[X]}
    (hD : D.Monic) (hsD : Squarefree D) (hE : E.Monic) (hsE : Squarefree E) :
    (D / gcd D E).Monic ∧ Squarefree (D / gcd D E) ∧
      IsCoprime E (D / gcd D E) ∧ (E*(D / gcd D E)).Monic ∧
      Squarefree (E*(D / gcd D E)) ∧
      (E*(D / gcd D E)).natDegree ≤ E.natDegree + D.natDegree := by
  have hH := monic_div_gcd (A := E) hD
  have hsH := squarefree_div_gcd (M := E) hsD
  have hc := (isCoprime_div_gcd_of_squarefree (M := E) hD.ne_zero hsD).symm
  refine ⟨hH, hsH, hc, hE.mul hH, squarefree_mul_iff.mpr ⟨hc.isRelPrime, hsE, hsH⟩, ?_⟩
  rw [Polynomial.natDegree_mul hE.ne_zero hH.ne_zero]
  exact Nat.add_le_add_left (Polynomial.natDegree_le_of_dvd
    (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left D E)) hD.ne_zero) _

end ChowlaAndTwinPrimeOverFqT
