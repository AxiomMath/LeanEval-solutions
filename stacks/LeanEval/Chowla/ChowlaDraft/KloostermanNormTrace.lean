import Mathlib
import LeanEval.Chowla.ChowlaDraft.FiniteExtensionNormConjugates
import LeanEval.Chowla.ChowlaDraft.KloostermanDirichletCharacter
import LeanEval.Chowla.ChowlaDraft.KloostermanFractionalReindex

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Norm polynomials and Kloosterman characters

The logarithmic derivative of the norm polynomial is a field trace, so the Kloosterman Dirichlet character at a norm polynomial is the additive phase of the trace; hence the complete Kloosterman sum over `K` is expressed via norm polynomials.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F K : Type*} [Field F] [Field K]

/-- Logarithmic derivatives add across a finite product with nonvanishing factors. -/
theorem polynomialLogDerivative_prod {ι : Type*} (s : Finset ι) (f : ι → K[X])
    (z : K) (hf : ∀ i ∈ s, (f i).eval z ≠ 0) :
    polynomialLogDerivative z (∏ i ∈ s, f i) = ∑ i ∈ s, polynomialLogDerivative z (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [polynomialLogDerivative]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, polynomialLogDerivative_mul,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
    · exact hf i (Finset.mem_insert_self i s)
    · rw [eval_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Logarithmic differentiation commutes with scalar extension. -/
theorem polynomialLogDerivative_map (φ : F →+* K) (z : F) (f : F[X]) :
    polynomialLogDerivative (φ z) (f.map φ) = φ (polynomialLogDerivative z f) := by
  simp only [polynomialLogDerivative, derivative_map, eval_map_apply, map_div₀]

variable (F K) [Algebra F K] [FiniteDimensional F K] [Finite K]

/-- The logarithmic derivative of the literal norm polynomial is a field trace. -/
theorem polynomialLogDerivative_normLinearPolynomial (x : K) (z : F)
    (hz : algebraMap F K z ≠ x) :
    polynomialLogDerivative z (normLinearPolynomial F K x) =
      Algebra.trace F K ((algebraMap F K z - x)⁻¹) := by
  apply FaithfulSMul.algebraMap_injective F K
  rw [←polynomialLogDerivative_map, normLinearPolynomial_map_eq_prod_finiteField,
    polynomialLogDerivative_prod, trace_eq_sum_automorphisms]
  · apply Finset.sum_congr rfl
    intro σ _
    simp [polynomialLogDerivative]
  · intro σ _
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    intro h
    apply hz
    apply σ.injective
    simpa only [AlgEquiv.commutes] using h

omit [Finite K] in
/-- The support of the actual norm-polynomial quotient character has exactly two exclusions. -/
theorem isCoprime_kloosterman_normLinearPolynomial_iff (x : K) :
    IsCoprime (kloostermanDirichletModulus F) (normLinearPolynomial F K x) ↔
      x ≠ 0 ∧ x ≠ -1 := by
  rw [isCoprime_kloostermanDirichletModulus_iff]
  simp only [normLinearPolynomial_eval, ne_eq, Algebra.norm_eq_zero_iff,
    map_zero, zero_sub, neg_eq_zero, map_neg, map_one, sub_eq_zero]
  exact and_congr Iff.rfl ne_comm

/-- The norm-polynomial Dirichlet phase is the actual finite-extension trace phase. -/
theorem kloostermanDirichletChar_normLinearPolynomial (ψ : AddChar F ℂ) (a b : F) (x : K) :
    kloostermanDirichletChar ψ a b
        (AdjoinRoot.mk (kloostermanDirichletModulus F) (normLinearPolynomial F K x)) =
      if x ≠ 0 ∧ x ≠ -1 then
        ψ (Algebra.trace F K (algebraMap F K a / x - algebraMap F K b / (x+1)))
      else 0 := by
  by_cases hx : x ≠ 0 ∧ x ≠ -1
  · rw [ite_eq_left hx, kloostermanDirichletChar_mk_of_coprime ψ a b _
      ((isCoprime_kloosterman_normLinearPolynomial_iff F K x).mpr hx)]
    congr 1
    have h0 := polynomialLogDerivative_normLinearPolynomial F K x 0
      (by simpa using hx.1.symm)
    have h1 := polynomialLogDerivative_normLinearPolynomial F K x (-1)
      (by simpa using hx.2.symm)
    simp only [map_zero, zero_sub, inv_neg, map_neg, map_one,
      show (-1-x : K) = -(x+1) by ring] at h0 h1
    simp only [mul_div_assoc]
    change -a * polynomialLogDerivative 0 (normLinearPolynomial F K x) +
      b * polynomialLogDerivative (-1) (normLinearPolynomial F K x) = _
    rw [h0, h1]
    simp only [neg_mul, mul_neg, neg_neg, div_eq_mul_inv,
      map_sub, ←Algebra.smul_def, map_smul]
    ring
  · rw [ite_eq_right hx, kloostermanDirichletChar_mk_of_not_coprime ψ a b _
      (fun h => hx ((isCoprime_kloosterman_normLinearPolynomial_iff F K x).mp h))]

omit [Finite K]
variable [Fintype K]

/-- Summing the actual quotient character yields the support-restricted trace phases. -/
theorem sum_kloostermanDirichletChar_normLinearPolynomial (ψ : AddChar F ℂ) (a b : F) :
    (∑ x : K, kloostermanDirichletChar ψ a b
      (AdjoinRoot.mk (kloostermanDirichletModulus F) (normLinearPolynomial F K x))) =
    ∑ x : K, if x ≠ 0 ∧ x ≠ -1 then
      ψ (Algebra.trace F K (algebraMap F K a / x - algebraMap F K b / (x+1))) else 0 := by
  exact Finset.sum_congr rfl (fun x _ => kloostermanDirichletChar_normLinearPolynomial F K ψ a b x)

/-- Fractional transport of the actual norm-polynomial character sum, including the missing unit. -/
theorem completeKloostermanSum_normLinearPolynomial (ψ : AddChar F ℂ) (a b : F) :
    completeKloostermanSum (ψ.compAddMonoidHom (Algebra.trace F K).toAddMonoidHom)
      (algebraMap F K b) (algebraMap F K a) =
    ψ (Algebra.trace F K (algebraMap F K (a+b))) *
      (1 + ∑ x : K, kloostermanDirichletChar ψ a b
        (AdjoinRoot.mk (kloostermanDirichletModulus F) (normLinearPolynomial F K x))) := by
  rw [sum_kloostermanDirichletChar_normLinearPolynomial]
  simpa only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, map_add] using
    completeKloostermanSum_fractional
      (ψ.compAddMonoidHom (Algebra.trace F K).toAddMonoidHom)
      (algebraMap F K a) (algebraMap F K b)

/-- The scalar introduced by fractional transport has complex norm one. -/
theorem norm_completeKloostermanSum_normLinearPolynomial (ψ : AddChar F ℂ) (a b : F) :
    ‖completeKloostermanSum (ψ.compAddMonoidHom (Algebra.trace F K).toAddMonoidHom)
      (algebraMap F K b) (algebraMap F K a)‖ =
    ‖1 + ∑ x : K, kloostermanDirichletChar ψ a b
      (AdjoinRoot.mk (kloostermanDirichletModulus F) (normLinearPolynomial F K x))‖ := by
  rw [sum_kloostermanDirichletChar_normLinearPolynomial]
  exact norm_completeKloostermanSum_fractional
    (ψ.compAddMonoidHom (Algebra.trace F K).toAddMonoidHom)
    (algebraMap F K a) (algebraMap F K b)

/-- Dropping the missing unit costs at most one in the actual extension-character sum. -/
theorem norm_sum_kloostermanDirichletChar_normLinearPolynomial_le (ψ : AddChar F ℂ) (a b : F) :
    ‖∑ x : K, kloostermanDirichletChar ψ a b
      (AdjoinRoot.mk (kloostermanDirichletModulus F) (normLinearPolynomial F K x))‖ ≤
    1 + ‖completeKloostermanSum (ψ.compAddMonoidHom (Algebra.trace F K).toAddMonoidHom)
      (algebraMap F K b) (algebraMap F K a)‖ := by
  rw [norm_completeKloostermanSum_normLinearPolynomial]
  have h := norm_sub_le (1 + ∑ x : K, kloostermanDirichletChar ψ a b
    (AdjoinRoot.mk (kloostermanDirichletModulus F) (normLinearPolynomial F K x))) (1 : ℂ)
  simpa only [add_sub_cancel_left, norm_one, add_comm] using h

end
end ChowlaAndTwinPrimeOverFqT
