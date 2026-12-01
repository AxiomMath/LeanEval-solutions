module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KummerValuationIrreducible

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Valuations of linear polynomials for Kummer irreducibility

The places `linearPolynomialPlace a` of `k(T)` attached to linear polynomials `T - a`, their valuations, and the irreducibility of `X^m - ∏ (T - aᵢ)^{eᵢ}` over `k(T)` for distinct `aᵢ` when `m` is primitive with respect to the exponents (`kummer_irreducible_linear_factor_product`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial WithZero IsDedekindDomain
open scoped WithZero

/-- The finite place defined by the linear polynomial `X-a`. -/
noncomputable def linearPolynomialPlace {k : Type*} [Field k] (a : k) :
    HeightOneSpectrum k[X] where
  asIdeal := Ideal.span {X-C a}
  isPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).mpr (prime_X_sub_C a)
  ne_bot := by simpa only [ne_eq, Ideal.span_singleton_eq_bot] using X_sub_C_ne_zero a

/-- The defining linear factor has order one at its own place. -/
theorem linearPolynomialPlace_self {k : Type*} [Field k] (a : k) :
    (linearPolynomialPlace a).intValuation (X-C a) = exp (-1) :=
  HeightOneSpectrum.intValuation_singleton _ (X_sub_C_ne_zero a) rfl

/-- A distinct linear factor is a unit at the given finite place. -/
theorem linearPolynomialPlace_other {k : Type*} [Field k] {a b : k} (hab : a ≠ b) :
    (linearPolynomialPlace a).intValuation (X-C b) = 1 := by
  apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
  change X-C b ∉ Ideal.span {X-C a}
  simpa only [Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot, eval_sub, eval_X, eval_C,
    sub_eq_zero] using hab

/-- The actual valuation of a product of distinct linear factors records its exponent. -/
theorem linearPolynomialPlace_prod {k ι : Type*} [Field k] [Fintype ι]
    (a : ι → k) (ha : Function.Injective a) (e : ι → ℕ) (i : ι) :
    (linearPolynomialPlace (a i)).valuation (RatFunc k)
      (algebraMap k[X] (RatFunc k) (∏ j, (X-C (a j))^(e j))) = exp (-(e i : ℤ)) := by
  classical
  rw [HeightOneSpectrum.valuation_of_algebraMap, map_prod]
  rw [Finset.prod_eq_single i]
  · rw [map_pow, linearPolynomialPlace_self, ←exp_nsmul]
    congr 1
    simp
  · intro j hj hji
    rw [map_pow, linearPolynomialPlace_other (fun h => hji (ha h).symm), one_pow]
  · simp

/-- Jointly primitive multiplicities of distinct linear factors imply Kummer irreducibility. -/
theorem kummer_irreducible_linear_factor_product {k ι : Type*} [Field k] [Fintype ι]
    (a : ι → k) (ha : Function.Injective a) (e : ι → ℕ) (m : ℕ) (hm : 0 < m)
    (hprimitive : ∀ d : ℕ, 0 < d → (∀ i, m ∣ d*e i) → m ∣ d) :
    Irreducible (X^m-C (algebraMap k[X] (RatFunc k) (∏ i, (X-C (a i))^(e i)))) := by
  apply kummer_irreducible_of_primitive_valuation_family
    (fun i => (linearPolynomialPlace (a i)).valuation (RatFunc k))
    (fun i => -(e i : ℤ)) m hm
  · intro hzero
    have hn : (∏ i, (X-C (a i))^(e i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))
    apply hn
    apply IsFractionRing.injective k[X] (RatFunc k)
    simpa only [map_zero] using hzero
  · exact linearPolynomialPlace_prod a ha e
  · intro d hd h
    apply hprimitive d hd
    intro i
    apply Int.natCast_dvd_natCast.mp
    simpa only [Nat.cast_mul, mul_neg, dvd_neg] using h i

end ChowlaAndTwinPrimeOverFqT
