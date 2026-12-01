import Mathlib
import LeanEval.Chowla.ChowlaDraft.RegularizedEulerFactors

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Absolute prime-power and finite-product summability for regularized Euler coefficients. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial BigOperators Classical

/-- The positive-exponent geometric series, with the zero exponent omitted. -/
theorem hasSum_pnat_geometric {r : ℝ} (hr : 0≤ r) (hr1 : r<1) :
    HasSum (fun e : ℕ+ => r^(e : ℕ)) (r/(1-r)) := by
  apply Equiv.pnatEquivNat.symm.hasSum_iff.mp
  simpa [Function.comp_def, Equiv.pnatEquivNat_symm_apply, pow_succ, div_eq_mul_inv,
    mul_comm] using (hasSum_geometric_of_lt_one hr hr1).mul_left r

variable {F : Type*} [Field F] [Finite F]

/-- The common local coefficient multiplier for all positive powers of a prime. -/
noncomputable def regularizedPrimeSign (h : F[X]) (P : primes F) : ℝ :=
  if (P : F[X]) ∣ h then 1 else -(polynomialTotient (P : F[X]) : ℝ)⁻¹

/-- Weighted positive-prime-power coefficients. -/
noncomputable def primePowerEulerWeight (h : F[X]) (z : ℝ) (pe : primes F × ℕ+) : ℝ :=
  regularizedPrimeSign h pe.1 * (z^(pe.1 : F[X]).natDegree/‖pe.1‖)^(pe.2 : ℕ)

/-- Regularized Euler deviation is the positive-exponent geometric local series. -/
theorem regularizedEulerFactor_sub_one_eq_primeSign (P : primes F) (h : F[X])
    {z : ℝ} (hz : 0≤ z) (hzq : z< Nat.card F) :
    regularizedEulerFactor P h z-1 = regularizedPrimeSign h P *
      (z^(P : F[X]).natDegree/‖P‖)/(1-z^(P : F[X]).natDegree/‖P‖) := by
  have hd := regularizedEulerFactor_denominator_lower P hz hzq
  have hden : 1-z^(P : F[X]).natDegree/‖P‖ ≠ 0 := (hd.1.trans_le hd.2).ne'
  by_cases hP : (P : F[X]) ∣ h
  · simp only [regularizedEulerFactor, regularizedPrimeSign, indicator, hP,
      not_true_eq_false, ite_false, ite_true, zero_mul, zero_div, sub_zero, one_mul]
    field_simp
    ring
  · rw [regularizedEulerFactor_sub_one_of_not_dvd P hP z hden]
    simp only [regularizedPrimeSign, hP, ite_false, polynomialTotient_prime_cast, div_eq_mul_inv, mul_inv_rev]
    ring

/-- The sum of absolute positive-prime-power coefficients is exactly the norm of
the regularized local deviation. -/
theorem hasSum_norm_primePowerEulerWeight (P : primes F) (h : F[X])
    {z : ℝ} (hz : 0≤ z) (hzq : z< Nat.card F) :
    HasSum (fun e : ℕ+ => ‖primePowerEulerWeight h z (P,e)‖)
      ‖regularizedEulerFactor P h z-1‖ := by
  let r := z^(P : F[X]).natDegree/‖P‖
  have hN : 0<‖P‖ := zero_lt_one.trans (one_lt_norm_prime P)
  have hr : 0≤ r := div_nonneg (pow_nonneg hz _) hN.le
  have hd := regularizedEulerFactor_denominator_lower P hz hzq
  have hden : 0<1-r := hd.1.trans_le hd.2
  have hr1 : r<1 := by linarith
  have hseries := (hasSum_pnat_geometric hr hr1).mul_left ‖regularizedPrimeSign h P‖
  have heq : ‖regularizedEulerFactor P h z-1‖ =
      ‖regularizedPrimeSign h P‖*(r/(1-r)) := by
    rw [regularizedEulerFactor_sub_one_eq_primeSign P h hz hzq]
    change ‖regularizedPrimeSign h P*r/(1-r)‖ = _
    rw [norm_div, norm_mul, Real.norm_of_nonneg hr, Real.norm_of_nonneg hden.le]
    ring
  rw [heq]
  convert hseries using 1 <;> first
    | rfl
    | (ext e
       change ‖regularizedPrimeSign h P * r^(e : ℕ)‖ = _
       rw [norm_mul, norm_pow, Real.norm_of_nonneg hr])

/-- All absolute prime-power coefficients are summable throughout `0≤ z< q`. -/
theorem summable_norm_primePowerEulerWeight {h : F[X]} (hh : h≠0)
    {z : ℝ} (hz : 0≤ z) (hzq : z< Nat.card F) :
    Summable (fun pe : primes F × ℕ+ => ‖primePowerEulerWeight h z pe‖) := by
  apply (summable_prod_of_nonneg (fun pe => norm_nonneg _)).mpr
  refine ⟨fun P => (hasSum_norm_primePowerEulerWeight P h hz hzq).summable, ?_⟩
  have he (P : primes F) := (hasSum_norm_primePowerEulerWeight P h hz hzq).tsum_eq
  simp_rw [he]
  exact summable_norm_regularizedEulerFactor_sub_one hh hz hzq

/-- Finite products over arbitrary prime-power labels form an absolutely summable
majorant, even before imposing the restriction of one exponent per prime. -/
theorem summable_finite_primePowerEulerWeight {h : F[X]} (hh : h≠0)
    {z : ℝ} (hz : 0≤ z) (hzq : z< Nat.card F) :
    Summable (fun s : Finset (primes F × ℕ+) =>
      ∏ pe ∈ s, ‖primePowerEulerWeight h z pe‖) := by
  exact summable_finsetProd_of_summable_nonneg (fun _ => norm_nonneg _)
    (summable_norm_primePowerEulerWeight hh hz hzq)

/-- An injective finite-label representation with product domination transfers
absolute summability to the represented arithmetic family. -/
theorem summable_of_finite_primePower_labels {A : Type*} {h : F[X]} (hh : h≠0)
    {z : ℝ} (hz : 0≤ z) (hzq : z< Nat.card F)
    (labels : A → Finset (primes F × ℕ+)) (hi : Function.Injective labels)
    (w : A → ℝ) (hw : ∀ a, ‖w a‖≤∏ pe ∈ labels a, ‖primePowerEulerWeight h z pe‖) :
    Summable w :=
  ((summable_finite_primePowerEulerWeight hh hz hzq).comp_injective hi).of_norm_bounded hw

end ChowlaAndTwinPrimeOverFqT
