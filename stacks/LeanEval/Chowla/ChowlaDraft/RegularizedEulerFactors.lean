import Mathlib
import LeanEval.Chowla.ChowlaDraft.PolynomialTotient
import LeanEval.Chowla.ChowlaDraft.SingularSeriesLocal

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Regularized Euler factors

Defines the local Euler factor `regularizedEulerFactor P h z` at a prime `P`, its value at `z = 1`, the infinite product, and elementary bounds for factors.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Filter
open scoped Polynomial

variable {F : Type*} [Field F] [Finite F]

/-- Geometric degree weights are summable over the monic primes below radius `1/q`. -/
theorem summable_prime_degree_weight {r : ℝ} (hr : 0 ≤ r)
    (hqr : (Nat.card F : ℝ) * r < 1) :
    Summable (fun P : primes F ↦ r ^ (P : F[X]).natDegree) := by
  let A := Σ d : ℕ, {f : F[X] // f.Monic ∧ f.natDegree = d}
  let w : A → ℝ := fun s ↦ r ^ s.1
  have hw : Summable w := by
    apply (summable_sigma_of_nonneg (fun s ↦ pow_nonneg hr s.1)).mpr
    constructor
    · intro d
      exact Summable.of_finite
    · have hg : Summable (fun d : ℕ ↦ ((Nat.card F : ℝ) * r) ^ d) :=
        summable_geometric_of_norm_lt_one (by
          rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hr)]
          exact hqr)
      convert hg using 1
      funext d
      change (∑' _ : {f : F[X] // f.Monic ∧ f.natDegree = d}, r ^ d) = _
      rw [tsum_const, card_monic_natDegree, nsmul_eq_mul, Nat.cast_pow, mul_pow]
  let i : primes F → A := fun P ↦ ⟨(P : F[X]).natDegree, ⟨P, P.property.1, rfl⟩⟩
  have hi : Function.Injective i := by
    intro P Q h
    apply Subtype.ext
    exact congrArg (fun s : A ↦ (s.2 : F[X])) h
  have hp := hw.comp_injective hi
  simpa only [Function.comp_def, w, i] using hp

/-- The regularized local Euler factor for the shifted Möbius/totient coefficients. -/
noncomputable def regularizedEulerFactor (P : primes F) (h : F[X]) (z : ℝ) : ℝ :=
  (1 - indicator (¬ (P : F[X]) ∣ h) * z ^ (P : F[X]).natDegree /
    (polynomialTotient (P : F[X]) : ℝ)) /
      (1 - z ^ (P : F[X]).natDegree / ‖P‖)

/-- Totient at a prime is its norm minus one, as a real number. -/
theorem polynomialTotient_prime_cast (P : primes F) :
    (polynomialTotient (P : F[X]) : ℝ) = ‖P‖ - 1 := by
  rw [polynomialTotient_of_irreducible P.property.2, norm_prime_eq_pow_natDegree,
    Nat.cast_sub (Nat.one_le_pow _ _ (Nat.card_pos (α := F))), Nat.cast_pow, Nat.cast_one]

/-- At weight one, regularization gives exactly the frozen singular-series local factor. -/
theorem regularizedEulerFactor_one (P : primes F) (h : F[X]) :
    regularizedEulerFactor P h 1 = singularSeriesLocalFactor P h := by
  have hN := one_lt_norm_prime P
  have hN0 : ‖P‖ ≠ 0 := ne_of_gt (by linarith)
  have hN1 : ‖P‖ - 1 ≠ 0 := ne_of_gt (by linarith)
  have hden : 1 - ‖P‖⁻¹ ≠ 0 :=
    ne_of_gt (sub_pos.mpr (inv_lt_one_of_one_lt₀ hN))
  rw [regularizedEulerFactor, polynomialTotient_prime_cast, one_pow, one_div,
    singularSeriesLocalFactor]
  field_simp

/-- The regularized product at weight one is the exact frozen singular series. -/
theorem tprod_regularizedEulerFactor_one (h : F[X]) :
    (∏' P : primes F, regularizedEulerFactor P h 1) = 𝔖_q h := by
  unfold 𝔖_q
  exact tprod_congr (fun P ↦ regularizedEulerFactor_one P h)

/-- Away from divisors of the shift, the regularized deviation gains a second prime norm. -/
theorem regularizedEulerFactor_sub_one_of_not_dvd (P : primes F) {h : F[X]}
    (hP : ¬ (P : F[X]) ∣ h) (z : ℝ)
    (hden : 1 - z ^ (P : F[X]).natDegree / ‖P‖ ≠ 0) :
    regularizedEulerFactor P h z - 1 =
      -(z ^ (P : F[X]).natDegree / ‖P‖) /
        ((‖P‖ - 1) * (1 - z ^ (P : F[X]).natDegree / ‖P‖)) := by
  have hN := one_lt_norm_prime P
  have hN0 : ‖P‖ ≠ 0 := ne_of_gt (by linarith)
  have hN1 : ‖P‖ - 1 ≠ 0 := ne_of_gt (by linarith)
  have hNz : ‖P‖ - z ^ (P : F[X]).natDegree ≠ 0 := by
    intro heq
    apply hden
    rw [← sub_eq_zero.mp heq, div_self hN0, sub_self]
  simp only [regularizedEulerFactor, polynomialTotient_prime_cast, indicator, hP,
    not_false_eq_true, ite_true, one_mul]
  field_simp
  ring

/-- A finite field has at least two elements (as a real inequality). -/
private theorem two_le_field_card : (2 : ℝ) ≤ Nat.card F := by
  let := Fintype.ofFinite F
  have h : 1 < Nat.card F := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F)
  exact_mod_cast h

/-- The denominator stays away from zero throughout the real interval `0 ≤ z < q`. -/
theorem regularizedEulerFactor_denominator_lower (P : primes F) {z : ℝ}
    (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    0 < 1 - z / Nat.card F ∧
      1 - z / Nat.card F ≤ 1 - z ^ (P : F[X]).natDegree / ‖P‖ := by
  have hq : (0 : ℝ) < Nat.card F := by have := two_le_field_card (F := F); linarith
  have ht : z / Nat.card F < 1 := (div_lt_one hq).mpr hzq
  have ht0 : 0 ≤ z / (Nat.card F : ℝ) := div_nonneg hz hq.le
  have hd : 1 ≤ (P : F[X]).natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_irreducible P.property.2)
  refine ⟨sub_pos.mpr ht, ?_⟩
  rw [norm_prime_eq_pow_natDegree, ← div_pow]
  have hb := pow_le_pow_of_le_one ht0 ht.le hd
  simpa only [pow_one] using sub_le_sub_left hb 1

/-- A uniform geometric majorant for a nonexceptional regularized local deviation. -/
theorem norm_regularizedEulerFactor_sub_one_le (P : primes F) {h : F[X]}
    (hP : ¬ (P : F[X]) ∣ h) {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    ‖regularizedEulerFactor P h z - 1‖ ≤
      (2 / (1 - z / Nat.card F)) * (z / (Nat.card F : ℝ) ^ 2) ^ (P : F[X]).natDegree := by
  have hq2 := two_le_field_card (F := F)
  have hq : (0 : ℝ) < Nat.card F := by linarith
  have hd : 0 < (P : F[X]).natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_irreducible P.property.2)
  have hN2 : 2 ≤ ‖P‖ := by
    rw [norm_prime_eq_pow_natDegree]
    exact hq2.trans (le_self_pow₀ (by linarith) hd.ne')
  have hb := regularizedEulerFactor_denominator_lower P hz hzq
  have hden : 0 < 1 - z ^ (P : F[X]).natDegree / ‖P‖ := hb.1.trans_le hb.2
  have hN : 0 < ‖P‖ := by linarith
  have hN1 : 0 < ‖P‖ - 1 := by linarith
  have ha : 0 ≤ z ^ (P : F[X]).natDegree / ‖P‖ :=
    div_nonneg (pow_nonneg hz _) hN.le
  rw [regularizedEulerFactor_sub_one_of_not_dvd P hP z (ne_of_gt hden),
    norm_div, norm_neg, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg (mul_nonneg hN1.le hden.le)]
  have hproduct : ‖P‖ * (1 - z / Nat.card F) / 2 ≤
      (‖P‖ - 1) * (1 - z ^ (P : F[X]).natDegree / ‖P‖) := by
    calc
      ‖P‖ * (1 - z / Nat.card F) / 2 =
          (‖P‖ / 2) * (1 - z / Nat.card F) := by ring
      _ ≤ (‖P‖ - 1) * (1 - z / Nat.card F) :=
        mul_le_mul_of_nonneg_right (by linarith) hb.1.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hb.2 hN1.le
  calc
    _ ≤ (z ^ (P : F[X]).natDegree / ‖P‖) /
        (‖P‖ * (1 - z / Nat.card F) / 2) :=
      div_le_div_of_nonneg_left ha (div_pos (mul_pos hN hb.1) (by norm_num)) hproduct
    _ = (2 / (1 - z / Nat.card F)) *
        ((z ^ (P : F[X]).natDegree / ‖P‖) / ‖P‖) := by
      have hδ : 1 - z / (Nat.card F : ℝ) ≠ 0 := hb.1.ne'
      field_simp
    _ = _ := by
      congr 1
      rw [norm_prime_eq_pow_natDegree, div_pow, pow_two, mul_pow]
      ring

/-- Absolute summability of the regularized deviations, with finitely many exceptional primes. -/
theorem summable_norm_regularizedEulerFactor_sub_one {h : F[X]} (hh : h ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    Summable (fun P : primes F ↦ ‖regularizedEulerFactor P h z - 1‖) := by
  have hq : (0 : ℝ) < Nat.card F := by have := two_le_field_card (F := F); linarith
  have hr : 0 ≤ z / (Nat.card F : ℝ) ^ 2 := div_nonneg hz (sq_nonneg _)
  have hqr : (Nat.card F : ℝ) * (z / (Nat.card F : ℝ) ^ 2) < 1 := by
    have heq : (Nat.card F : ℝ) * (z / (Nat.card F : ℝ) ^ 2) = z / Nat.card F := by
      field_simp
    rw [heq]
    exact (div_lt_one hq).mpr hzq
  apply ((summable_prime_degree_weight hr hqr).mul_left
    (2 / (1 - z / Nat.card F))).of_norm_bounded_eventually
  filter_upwards [(finite_prime_divisors hh).eventually_cofinite_notMem] with P hP
  rw [norm_norm]
  exact norm_regularizedEulerFactor_sub_one_le P hP hz hzq

end ChowlaAndTwinPrimeOverFqT
