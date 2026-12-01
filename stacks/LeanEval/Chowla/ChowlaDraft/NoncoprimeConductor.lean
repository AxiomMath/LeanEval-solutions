import Mathlib
import LeanEval.Chowla.ChowlaDraft.NoncoprimeCanonicalFiber
import LeanEval.Chowla.ChowlaDraft.PrincipalCharacterInflation
import LeanEval.Chowla.ChowlaDraft.ResidualConductor

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Principal common-factor restrictions do not remove odd Jacobi conductor factors. -/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F]

private theorem coprime_left_of_dvd {A B f : F[X]} (h : A ∣ B) (hf : IsCoprime B f) :
    IsCoprime A f := by
  obtain ⟨C,rfl⟩ := h
  exact hf.of_mul_left_left

private theorem coprime_of_congr_one {H f : F[X]} (h : H ∣ f-1) : IsCoprime H f := by
  obtain ⟨v,hv⟩ := h
  refine ⟨-v,1,?_⟩
  linear_combination hv

variable [Fintype F] {D B U P : F[X]}

/-- A missing odd prime has a negative Jacobi witness avoiding any additional
squarefree modulus, while retaining the original congruence condition. -/
theorem exists_jacobi_neg_one_coprime_extra (hF : ringChar F ≠ 2)
    (hD : D.Monic) (hB : B.Monic) (hsB : Squarefree B)
    (hP : P ∈ oddFactorSet D) (hPU : ¬P ∣ U) :
    ∃ f : F[X], IsCoprime D f ∧ IsCoprime B f ∧ U ∣ f-1 ∧ jacobiSymbol D f = -1 := by
  obtain ⟨hPI,_,hPD⟩ := (Polynomial.mem_normalizedFactors_iff hD.ne_zero).mp
    (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1)
  let H := B / gcd B P
  have hcPH : IsCoprime P H := (isCoprime_div_gcd_of_squarefree hB.ne_zero hsB).symm
  have hPH : ¬P ∣ H := fun h => hPI.not_isUnit (hcPH.isUnit_of_dvd h)
  have hPUH : ¬P ∣ U*H := by
    intro h
    exact ((hPI.prime.dvd_mul).mp h).elim hPU hPH
  obtain ⟨f,hDf,hcong,hneg⟩ :=
    exists_jacobiSymbol_neg_one_of_mem_oddFactorSet hF hD hP hPUH
  have hHf : IsCoprime H f := coprime_of_congr_one ((dvd_mul_left H U).trans hcong)
  have hGf : IsCoprime (gcd B P) f :=
    coprime_left_of_dvd ((gcd_dvd_right B P).trans hPD) hDf
  have hprod : gcd B P * H = B :=
    EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_left hB.ne_zero) (gcd_dvd_left B P)
  refine ⟨f,hDf,?_,(dvd_mul_right U H).trans hcong,hneg⟩
  rw [← hprod]
  exact hGf.mul_left hHf

/-- Testing Jacobi only on units avoiding an extra squarefree modulus still detects
every odd conductor prime. -/
theorem oddRadical_dvd_iff_jacobi_trivial_coprime_extra (hF : ringChar F ≠ 2)
    (hD : D.Monic) (hB : B.Monic) (hsB : Squarefree B) :
    oddRadical D ∣ U ↔ ∀ f : F[X], IsCoprime D f → IsCoprime B f →
      U ∣ f-1 → jacobiSymbol D f = 1 := by
  constructor
  · exact fun h f hf _ hc => jacobiSymbol_eq_one_of_oddRadical_dvd hD h hf hc
  · intro h
    apply Finset.prod_dvd_of_coprime
    · intro P hP Q hQ hne
      have hp := (Polynomial.mem_normalizedFactors_iff hD.ne_zero).mp
        (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1)
      have hq := (Polynomial.mem_normalizedFactors_iff hD.ne_zero).mp
        (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hQ).1)
      exact isCoprime_of_distinct_monic_irreducible hp.2.1 hq.2.1 hp.1 hq.1 hne
    · intro P hP
      by_contra hn
      obtain ⟨f,hDf,hBf,hcong,hneg⟩ := exists_jacobi_neg_one_coprime_extra hF hD hB hsB hP hn
      have hone := h f hDf hBf hcong
      rw [hneg] at hone
      norm_num at hone

/-- After inflating by an extra principal character, principality following two
factor removals still forces the old odd conductor into the removed product. -/
theorem oddRadical_dvd_of_inflated_iterated_principal (hF : ringChar F ≠ 2)
    (hD : D.Monic) (hB : B.Monic) (hsB : Squarefree B) (M U : F[X])
    (hχ : iteratedAffineResidualCharacter
      ((principalCharacterInflation_modulus_properties hB hsB
        (monic_polynomialRadical D) (squarefree_polynomialRadical D)).2.2.2.1)
      ((principalCharacterInflation_modulus_properties hB hsB
        (monic_polynomialRadical D) (squarefree_polynomialRadical D)).2.2.2.2.1)
      M U (principalCharacterInflation hB hsB (polynomialRadical D) (radicalJacobi hD)) = 1) :
    oddRadical D ∣ M*U := by
  apply (oddRadical_dvd_iff_jacobi_trivial_coprime_extra hF hD hB hsB).mpr
  intro f hDf hBf hcong
  have hRf : IsCoprime (polynomialRadical D) f :=
    (isCoprime_polynomialRadical_iff hD f).mpr hDf
  have hHf : IsCoprime (B / gcd B (polynomialRadical D)) f :=
    coprime_left_of_dvd (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left B _)) hBf
  have hone := iteratedAffineResidualCharacter_eq_one_imp_trivial
    ((principalCharacterInflation_modulus_properties hB hsB
      (monic_polynomialRadical D) (squarefree_polynomialRadical D)).2.2.2.1)
    ((principalCharacterInflation_modulus_properties hB hsB
      (monic_polynomialRadical D) (squarefree_polynomialRadical D)).2.2.2.2.1)
    M U (principalCharacterInflation hB hsB (polynomialRadical D) (radicalJacobi hD))
    hχ f (hRf.mul_left hHf) hcong
  rw [principalCharacterInflation_eval, radicalJacobi_mk,
    MulChar.one_apply ((polynomial_quotient_mk_isUnit_iff_isCoprime B f).mpr hBf), mul_one] at hone
  exact hone

/-- The exact noncoprime fiber character remains nonprincipal after removing `U`
whenever an old odd conductor factor lies outside the removed product. -/
theorem noncoprimeFiberCharacter_residual_ne_one (hF : ringChar F ≠ 2)
    {B T : F[X]} (hB : B.Monic) (hsB : Squarefree B) (hT : T≠0) (M U : F[X])
    (hnot : ¬oddRadical (normalize T) ∣ M*U) :
    affineResidualCharacter
      (monic_div_gcd (noncoprimeFiberFullModulus_properties hB hsB T).1)
      (squarefree_div_gcd (noncoprimeFiberFullModulus_properties hB hsB T).2) U
      (noncoprimeFiberCharacter hB hsB M hT) ≠ 1 := by
  intro h
  apply hnot
  exact oddRadical_dvd_of_inflated_iterated_principal hF (Polynomial.monic_normalize hT) hB hsB M U h

end ChowlaAndTwinPrimeOverFqT
