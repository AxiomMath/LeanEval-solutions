import Mathlib
import LeanEval.Chowla.ChowlaDraft.PrimeProgressionCoefficients

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Counting supported monic polynomials

Finite type `SupportedMonicDegree M n` of monic polynomials of degree `n` supported on primes of `M`; its cardinality is subexponential in the degrees uniformly in `M`, and equals the regularized progression coefficient.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
variable {F : Type*} [Field F] [Finite F]

/-- Monic polynomials of fixed degree supported on the prime divisors of a modulus. -/
def SupportedMonicDegree (M : F[X]) (n : ℕ) :=
  {f : MonicDegree F n // ∀ P ∈ (normalizedFactors f.val).toFinset, P∣M}

/-- Monic polynomials of fixed degree supported on the primes of `M` form a finite type. -/
instance (M : F[X]) (n : ℕ) : Finite (SupportedMonicDegree M n) :=
  inferInstanceAs (Finite {f : MonicDegree F n // ∀ P ∈ (normalizedFactors f.val).toFinset, P∣M})

/-- The regularized progression coefficient is exactly the supported-polynomial count
normalized by the degree-stratum cardinality. -/
theorem card_supportedMonicDegree_eq (M : F[X]) (n : ℕ) :
    (Nat.card (SupportedMonicDegree M n) : ℝ) =
      (Nat.card F : ℝ)^n*regularizedPrimeProgressionCoefficient M n := by
  let : Fintype (MonicDegree F n) := Fintype.ofFinite _
  let : Fintype (SupportedMonicDegree M n) := Fintype.ofFinite _
  have hq : (Nat.card F : ℝ)≠0 := by exact_mod_cast (Nat.card_pos (α := F)).ne'
  change (Nat.card {f : MonicDegree F n // ∀ P ∈ (normalizedFactors f.val).toFinset, P∣M} : ℝ)=_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [regularizedPrimeProgressionCoefficient, tsum_fintype, Finset.mul_sum]
  have ht (f : MonicDegree F n) :
      (Nat.card F : ℝ)^n*regularizedPolynomialWeight (coprimeMobiusNormWeight M) f.val =
        if ∀ P ∈ (normalizedFactors f.val).toFinset, P∣M then (1 : ℝ) else 0 := by
    rw [regularized_coprimeMobiusNormWeight_eq f.property.1, f.property.2]
    split_ifs <;> simp [hq]
  simp_rw [ht]
  simp

/-- Supported monic polynomials grow subexponentially in the combined modulus and
polynomial degrees, with one constant for every nonzero modulus. -/
theorem card_supportedMonicDegree_le (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0< C ∧ ∀ M : F[X], M≠0 → ∀ n : ℕ,
      (Nat.card (SupportedMonicDegree M n) : ℝ)≤
        C*(Nat.card F : ℝ)^(η*((M.natDegree : ℝ)+n)) := by
  have hq : (1 : ℝ)< Nat.card F := by
    let := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 := zero_lt_one.trans hq
  let a : ℝ := (Nat.card F : ℝ)^η
  let z : ℝ := (Nat.card F : ℝ)^(1-η)
  have ha : 1< a := Real.one_lt_rpow hq hη
  have hz : 0< z := Real.rpow_pos_of_pos hq0 _
  have hzq : z< Nat.card F := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hq (by linarith : 1-η<1)
  obtain ⟨C,hC,hbound⟩ := regularizedPrimeProgressionCoefficient_le_const_pow (F := F) ha hz hzq
  refine ⟨C,hC,fun M hM n => ?_⟩
  have hcoef := hbound M hM n
  rw [Real.norm_of_nonneg (regularizedPrimeProgressionCoefficient_nonneg M n)] at hcoef
  have hqa : (Nat.card F : ℝ)*z⁻¹=a := by
    dsimp [z,a]
    rw [← Real.rpow_neg hq0.le]
    nth_rw 1 [← Real.rpow_one (Nat.card F : ℝ)]
    rw [← Real.rpow_add hq0]
    congr 1
    ring
  calc
    _ = (Nat.card F : ℝ)^n*regularizedPrimeProgressionCoefficient M n := card_supportedMonicDegree_eq M n
    _ ≤ (Nat.card F : ℝ)^n*(C*a^M.natDegree*z⁻¹^n) :=
      mul_le_mul_of_nonneg_left hcoef (pow_nonneg hq0.le _)
    _ = C*a^M.natDegree*((Nat.card F : ℝ)*z⁻¹)^n := by rw [mul_pow]; ring
    _ = C*(Nat.card F : ℝ)^(η*((M.natDegree : ℝ)+n)) := by
      rw [hqa, mul_assoc, ← pow_add]
      dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, Nat.cast_add]

/-- Summing the supported degree strata loses only a fixed geometric factor. -/
theorem sum_card_supportedMonicDegree_le (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0< C ∧ ∀ M : F[X], M≠0 → ∀ d : ℕ,
      (∑ n ∈ Finset.range (d+1), (Nat.card (SupportedMonicDegree M n) : ℝ))≤
        C*(Nat.card F : ℝ)^(η*((M.natDegree : ℝ)+d)) := by
  have hq : (1 : ℝ)< Nat.card F := by
    let := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 := zero_lt_one.trans hq
  let r : ℝ := (Nat.card F : ℝ)^η
  have hr : 1< r := Real.one_lt_rpow hq hη
  have hr0 : 0< r := zero_lt_one.trans hr
  obtain ⟨C,hC,hbound⟩ := card_supportedMonicDegree_le (F := F) η hη
  refine ⟨C*r/(r-1),by positivity,fun M hM d => ?_⟩
  have hp (n : ℕ) : (Nat.card F : ℝ)^(η*((M.natDegree : ℝ)+n))=r^M.natDegree*r^n := by
    rw [← pow_add]
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, Nat.cast_add]
  calc
    _ ≤ ∑ n ∈ Finset.range (d+1), C*(r^M.natDegree*r^n) := by
      apply Finset.sum_le_sum
      intro n _
      simpa only [hp] using hbound M hM n
    _ = C*r^M.natDegree*((r^(d+1)-1)/(r-1)) := by
      simp_rw [← mul_assoc]
      rw [← Finset.mul_sum, geom_sum_eq hr.ne']
    _ ≤ C*r^M.natDegree*(r^(d+1)/(r-1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by linarith)
      linarith
    _ = (C*r/(r-1))*(Nat.card F : ℝ)^(η*((M.natDegree : ℝ)+d)) := by
      rw [hp, pow_succ]
      ring

end ChowlaAndTwinPrimeOverFqT
