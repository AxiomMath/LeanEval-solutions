import Mathlib
import LeanEval.Chowla.ChowlaDraft.RegularizedMobiusCoefficients
import LeanEval.Chowla.ChowlaDraft.TotientEulerFactors

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Local coefficients of the regularized Möbius–totient weight

Multiplicativity and prime-power evaluation of the regularized coprime Möbius/totient weight, giving its Euler product description.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F]

/-- The weighted coprime Möbius/totient coefficient of a squarefree prime product factors. -/
theorem coprimeMobiusTotientWeight_prod_mul_pow (s : Finset F[X])
    (hs : ∀ P ∈ s, Irreducible P ∧ P.Monic) (h : F[X]) (x : ℝ) :
    coprimeMobiusTotientWeight h (∏ P ∈ s, P) * x ^ (∏ P ∈ s, P).natDegree =
      ∏ P ∈ s, if IsCoprime P h then -(x ^ P.natDegree / (polynomialTotient P : ℝ))
        else 0 := by
  rw [Finset.prod_ite_zero]
  simp only [← IsCoprime.prod_left_iff]
  unfold coprimeMobiusTotientWeight
  split_ifs with hc
  · rw [moebius_prod_monic_irreducible s hs,
      polynomialTotient_prod_monic_irreducible s hs,
      Polynomial.natDegree_prod_of_monic s (fun P ↦ P) (fun P hP ↦ (hs P hP).2)]
    simp only [Finset.prod_neg, Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum,
      Nat.cast_prod, Int.cast_pow, Int.cast_neg, Int.cast_one]
    ring
  · simp

/-- The finite divisor generating sum is the product of its coprime local Euler factors. -/
theorem tsum_coprimeMobiusTotientWeight_divisors_mul_pow {f : F[X]} (hf : f.Monic)
    (h : F[X]) (x : ℝ) :
    (∑' D : monicDivisors f,
      coprimeMobiusTotientWeight h D * x ^ (D : F[X]).natDegree) =
      ∏ P ∈ (normalizedFactors f).toFinset,
        (1 + if IsCoprime P h then -(x ^ P.natDegree / (polynomialTotient P : ℝ)) else 0) := by
  have hsupport : Function.support (fun D : monicDivisors f ↦
      coprimeMobiusTotientWeight h D * x ^ (D : F[X]).natDegree) ⊆
        {D | Squarefree (D : F[X])} := by
    intro D hD
    by_contra hns
    apply hD
    simp [coprimeMobiusTotientWeight, moebius_of_not_squarefree hns]
  calc
    _ = ∑' D : {D : monicDivisors f // Squarefree (D : F[X])},
        coprimeMobiusTotientWeight h D.val * x ^ (D.val : F[X]).natDegree :=
      (tsum_subtype_eq_of_support_subset hsupport).symm
    _ = ∑' s : ↥((normalizedFactors f).toFinset.powerset),
        coprimeMobiusTotientWeight h (∏ P ∈ s.val, P) * x ^ (∏ P ∈ s.val, P).natDegree :=
      ((squarefreeMonicDivisorsEquivPowerset hf).symm.tsum_eq
        (fun D ↦ coprimeMobiusTotientWeight h D.val * x ^ (D.val : F[X]).natDegree)).symm
    _ = ∑ s ∈ (normalizedFactors f).toFinset.powerset,
        coprimeMobiusTotientWeight h (∏ P ∈ s, P) * x ^ (∏ P ∈ s, P).natDegree :=
      Finset.tsum_subtype (normalizedFactors f).toFinset.powerset
        (fun s : Finset F[X] ↦ coprimeMobiusTotientWeight h (∏ P ∈ s, P) *
          x ^ (∏ P ∈ s, P).natDegree)
    _ = ∑ s ∈ (normalizedFactors f).toFinset.powerset,
        ∏ P ∈ s, if IsCoprime P h then -(x ^ P.natDegree / (polynomialTotient P : ℝ))
          else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      apply coprimeMobiusTotientWeight_prod_mul_pow
      intro P hP
      have hmem := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
        (Multiset.mem_toFinset.mp ((Finset.mem_powerset.mp hs) hP))
      exact ⟨hmem.1, hmem.2.1⟩
    _ = _ := (Finset.prod_one_add _).symm

variable [Finite F]

/-- Regularized coefficients factor over the distinct normalized prime divisors. -/
theorem regularized_coprimeMobiusTotientWeight_eq_prod {f : F[X]} (hf : f.Monic)
    (h : F[X]) :
    regularizedPolynomialWeight (coprimeMobiusTotientWeight h) f =
      ((Nat.card F : ℝ) ^ f.natDegree)⁻¹ *
        ∏ P ∈ (normalizedFactors f).toFinset,
          if P ∣ h then 1 else -1 / (polynomialTotient P : ℝ) := by
  rw [regularizedPolynomialWeight, tsum_coprimeMobiusTotientWeight_divisors_mul_pow hf]
  congr 1
  apply Finset.prod_congr rfl
  intro P hP
  have hPI := ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
    (Multiset.mem_toFinset.mp hP)).1
  by_cases hPh : P ∣ h
  · have hc : ¬ IsCoprime P h := fun hc ↦ hPI.not_isUnit (hc.isUnit_of_dvd hPh)
    simp [hPh, hc]
  · have hc : IsCoprime P h := (hPI.isCoprime_or_dvd h).resolve_right hPh
    simp only [hPh, hc, ite_true, ite_false]
    have hφ : (polynomialTotient P : ℝ) ≠ 0 := by
      exact_mod_cast (polynomialTotient_pos hPI.ne_zero).ne'
    have hq : (Nat.card F : ℝ) ^ P.natDegree = (polynomialTotient P : ℝ) + 1 := by
      rw [polynomialTotient_of_irreducible hPI,
        Nat.cast_sub (Nat.one_le_pow _ _ (Nat.card_pos (α := F))), Nat.cast_pow, Nat.cast_one]
      ring
    rw [hq]
    field_simp
    ring

/-- The nonconstant prime-power coefficients have one local factor and inverse norm decay. -/
theorem regularized_coprimeMobiusTotientWeight_prime_pow (P : primes F) (h : F[X])
    {j : ℕ} (hj : 0 < j) :
    regularizedPolynomialWeight (coprimeMobiusTotientWeight h) ((P : F[X]) ^ j) =
      ((Nat.card F : ℝ) ^ (j * (P : F[X]).natDegree))⁻¹ *
        (if (P : F[X]) ∣ h then 1 else -1 / (polynomialTotient (P : F[X]) : ℝ)) := by
  rw [regularized_coprimeMobiusTotientWeight_eq_prod (P.property.1.pow j),
    P.property.2.normalizedFactors_pow, P.property.1.normalize_eq_self,
    Multiset.toFinset_replicate, ite_eq_right hj.ne', Finset.prod_singleton,
    Polynomial.natDegree_pow]

/-- The unit polynomial has regularized coefficient one. -/
@[simp] theorem regularized_coprimeMobiusTotientWeight_one (h : F[X]) :
    regularizedPolynomialWeight (coprimeMobiusTotientWeight h) 1 = 1 := by
  rw [regularized_coprimeMobiusTotientWeight_eq_prod Polynomial.monic_one]
  simp

/-- Regularized polynomial coefficients are multiplicative on monic coprime inputs. -/
theorem regularized_coprimeMobiusTotientWeight_mul {f g : F[X]}
    (hf : f.Monic) (hg : g.Monic) (hfg : IsCoprime f g) (h : F[X]) :
    regularizedPolynomialWeight (coprimeMobiusTotientWeight h) (f * g) =
      regularizedPolynomialWeight (coprimeMobiusTotientWeight h) f *
        regularizedPolynomialWeight (coprimeMobiusTotientWeight h) g := by
  have hdisj : Disjoint (normalizedFactors f).toFinset (normalizedFactors g).toFinset := by
    apply Finset.disjoint_left.mpr
    intro P hP hQ
    have hp := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp (Multiset.mem_toFinset.mp hP)
    have hq := (Polynomial.mem_normalizedFactors_iff hg.ne_zero).mp (Multiset.mem_toFinset.mp hQ)
    exact hp.1.not_isUnit (hfg.isUnit_of_dvd' hp.2.2 hq.2.2)
  rw [regularized_coprimeMobiusTotientWeight_eq_prod (hf.mul hg),
    regularized_coprimeMobiusTotientWeight_eq_prod hf,
    regularized_coprimeMobiusTotientWeight_eq_prod hg,
    Polynomial.natDegree_mul hf.ne_zero hg.ne_zero,
    normalizedFactors_mul hf.ne_zero hg.ne_zero, Multiset.toFinset_add,
    Finset.prod_union hdisj, pow_add, mul_inv_rev]
  ring

end ChowlaAndTwinPrimeOverFqT
