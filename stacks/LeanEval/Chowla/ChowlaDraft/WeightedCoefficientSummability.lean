import Mathlib
import LeanEval.Chowla.ChowlaDraft.MonicPrimePowerLabels
import LeanEval.Chowla.ChowlaDraft.PrimePowerEulerSummability
import LeanEval.Chowla.ChowlaDraft.RegularizedLocalCoefficients

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Prime-power factorization and weighted absolute summability of regularized coefficients. -/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
/-- The product of local signs over prime-power labels is the distinct-prime local product. -/
theorem prod_regularizedPrimeSign_labels (f : {f : F[X] // f.Monic}) (h : F[X]) :
    (∏ pe ∈ monicPrimePowerLabels f, regularizedPrimeSign h pe.1) =
      ∏ P ∈ (normalizedFactors f.val).toFinset,
        if P ∣ h then 1 else -1 / (polynomialTotient P : ℝ) := by
  rw [monicPrimePowerLabels, Finset.prod_map]
  change (∏ P ∈ (normalizedFactors f.val).toFinset.attach,
    if P.val ∣ h then 1 else -(polynomialTotient P.val : ℝ)⁻¹) = _
  rw [Finset.prod_attach (normalizedFactors f.val).toFinset
    (fun P : F[X] => if P ∣ h then (1 : ℝ) else -(polynomialTotient P : ℝ)⁻¹)]
  simp only [neg_div, one_div]

/-- Weighted regularized polynomial coefficients are exactly the finite product of local
prime-power weights. This algebraic identity does not require `h≠0` or any restriction on `z`. -/
theorem weighted_regularizedPolynomialWeight_eq_prod (f : {f : F[X] // f.Monic})
    (h : F[X]) (z : ℝ) :
    regularizedPolynomialWeight (coprimeMobiusTotientWeight h) f.val * z ^ f.val.natDegree =
      ∏ pe ∈ monicPrimePowerLabels f, primePowerEulerWeight h z pe := by
  have hpow : (∏ pe ∈ monicPrimePowerLabels f,
      (z ^ pe.1.val.natDegree / ‖pe.1‖) ^ (pe.2 : ℕ)) =
      (z / (Nat.card F : ℝ)) ^ f.val.natDegree := by
    simp_rw [norm_prime_eq_pow_natDegree, ← div_pow, ← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    simpa only [Nat.mul_comm] using sum_monicPrimePowerLabels_degree f
  symm
  simp only [primePowerEulerWeight, Finset.prod_mul_distrib]
  rw [prod_regularizedPrimeSign_labels, hpow,
    regularized_coprimeMobiusTotientWeight_eq_prod f.property, div_pow]
  ring

/-- The regularized polynomial coefficients are absolutely summable with every weight below `q`. -/
theorem summable_weighted_regularizedPolynomialWeight {h : F[X]} (hh : h ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    Summable (fun f : {f : F[X] // f.Monic} =>
      regularizedPolynomialWeight (coprimeMobiusTotientWeight h) f.val * z ^ f.val.natDegree) := by
  apply summable_of_finite_primePower_labels hh hz hzq monicPrimePowerLabels
    monicPrimePowerLabels_injective
  intro f
  rw [weighted_regularizedPolynomialWeight_eq_prod, norm_prod]

/-- Explicit absolute-value form of weighted polynomial summability. -/
theorem summable_norm_weighted_regularizedPolynomialWeight {h : F[X]} (hh : h ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    Summable (fun f : {f : F[X] // f.Monic} =>
      ‖regularizedPolynomialWeight (coprimeMobiusTotientWeight h) f.val‖ * z ^ f.val.natDegree) := by
  simpa only [norm_mul, norm_pow, Real.norm_of_nonneg hz] using
    (summable_weighted_regularizedPolynomialWeight hh hz hzq).norm

omit [Finite F] in
/-- Forgetting the degree label is injective, since a monic polynomial determines its degree. -/
theorem monicDegree_sigma_forget_injective : Function.Injective
    (fun s : Σ n : ℕ, MonicDegree F n =>
      (⟨s.2.val, s.2.property.1⟩ : {f : F[X] // f.Monic})) := by
  rintro ⟨n, f⟩ ⟨m, g⟩ h
  have hp : f.val = g.val := congrArg Subtype.val h
  have hnm : n = m := f.property.2.symm.trans ((congrArg Polynomial.natDegree hp).trans g.property.2)
  subst m
  have hfg : f = g := Subtype.ext hp
  subst g
  rfl

/-- Degree-grouped weighted regularized coefficients are summable. -/
theorem summable_weighted_regularizedMobiusTotientCoefficient {h : F[X]} (hh : h ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    Summable (fun n : ℕ => regularizedMobiusTotientCoefficient h n * z ^ n) := by
  have hs := (summable_weighted_regularizedPolynomialWeight hh hz hzq).comp_injective
    (monicDegree_sigma_forget_injective (F := F))
  have hg := hs.sigma
  convert hg using 1 <;> first
    | rfl
    | (funext n
       change regularizedMobiusTotientCoefficient h n * z ^ n =
         ∑' f : MonicDegree F n,
           regularizedPolynomialWeight (coprimeMobiusTotientWeight h) f.val * z ^ f.val.natDegree
       simp_rw [show ∀ f : MonicDegree F n, f.val.natDegree = n from fun f => f.property.2]
       exact (tsum_mul_right).symm)

/-- Weighted absolute degree coefficients are summable throughout the same interval. -/
theorem summable_weighted_norm_regularizedMobiusTotientCoefficient {h : F[X]} (hh : h ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    Summable (fun n : ℕ => z ^ n * ‖regularizedMobiusTotientCoefficient h n‖) := by
  simpa only [norm_mul, norm_pow, Real.norm_of_nonneg hz, mul_comm] using
    (summable_weighted_regularizedMobiusTotientCoefficient hh hz hzq).norm

end ChowlaAndTwinPrimeOverFqT
