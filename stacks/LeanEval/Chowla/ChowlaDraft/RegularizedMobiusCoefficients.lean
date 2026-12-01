import Mathlib
import LeanEval.Chowla.ChowlaDraft.MobiusDegreeSum
import LeanEval.Chowla.ChowlaDraft.PolynomialTotient

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Regularized Möbius coefficients

Defines the regularized polynomial weight, the coprime Möbius/totient weight and the raw coefficients `rawMobiusTotientCoefficient`, with their degree-wise sums.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F] [Finite F]

/-- Real weighted divisor sums reindexed by monic factor degrees. -/
theorem tsum_monicDegree_divisors_real (d : ℕ) (a : F[X] → ℝ) :
    (∑' f : MonicDegree F d, ∑' g : monicDivisors (f : F[X]), a g) =
      ∑ i ∈ Finset.range (d + 1),
        (∑' g : MonicDegree F i, a g) * (Nat.card F : ℝ) ^ (d - i) := by
  classical
  let : ∀ n : ℕ, Fintype (MonicDegree F n) := fun n ↦
    @Fintype.ofFinite _ (finiteMonicNatDegree (F := F) n)
  let : ∀ f : MonicDegree F d, Fintype (monicDivisors (f : F[X])) :=
    fun f ↦ (finite_monicDivisors f.prop.1.ne_zero).fintype
  have hcard (n : ℕ) : (Fintype.card (MonicDegree F n) : ℝ) = (Nat.card F : ℝ) ^ n := by
    rw [← Nat.card_eq_fintype_card, card_monic_natDegree, Nat.cast_pow]
  simp only [tsum_fintype]
  calc
    (∑ f : MonicDegree F d, ∑ g : monicDivisors (f : F[X]), a g) =
        ∑ t : (f : MonicDegree F d) × monicDivisors (f : F[X]), a t.2 :=
      by
        exact (Fintype.sum_sigma (fun t : (f : MonicDegree F d) ×
          monicDivisors (f : F[X]) ↦ a t.2)).symm
    _ = ∑ s : (i : Fin (d + 1)) × (MonicDegree F i × MonicDegree F (d - i)),
        a s.2.1 := by
      simpa only [monicFactorPairsEquiv_apply_snd_val] using
        ((monicFactorPairsEquiv (F := F) d).sum_comp (fun t ↦ a t.2)).symm
    _ = ∑ i : Fin (d + 1),
        (∑ g : MonicDegree F i, a g) * (Nat.card F : ℝ) ^ (d - i) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      rw [← Finset.mul_sum, mul_comm]
    _ = _ := by
      exact Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ (∑ g : MonicDegree F i, a g) * (Nat.card F : ℝ) ^ (d - i)) (d + 1)

/-- Regularization convolves a polynomial weight with the inverse norm weight. -/
noncomputable def regularizedPolynomialWeight (a : F[X] → ℝ) (f : F[X]) : ℝ :=
  ((Nat.card F : ℝ) ^ f.natDegree)⁻¹ *
    ∑' D : monicDivisors f, a D * (Nat.card F : ℝ) ^ (D : F[X]).natDegree

/-- Regularized degree coefficients are the cumulative sums of the raw coefficients. -/
theorem tsum_regularizedPolynomialWeight (a : F[X] → ℝ) (n : ℕ) :
    (∑' f : MonicDegree F n, regularizedPolynomialWeight a f) =
      ∑ j ∈ Finset.range (n + 1), ∑' D : MonicDegree F j, a D := by
  have hq : (Nat.card F : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := F)).ne'
  simp only [regularizedPolynomialWeight]
  simp_rw [show ∀ f : MonicDegree F n, (f : F[X]).natDegree = n from fun f ↦ f.prop.2]
  rw [tsum_mul_left, tsum_monicDegree_divisors_real n
    (fun D : F[X] ↦ a D * (Nat.card F : ℝ) ^ D.natDegree), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp_rw [show ∀ D : MonicDegree F j, (D : F[X]).natDegree = j from fun D ↦ D.prop.2]
  rw [tsum_mul_right, mul_assoc, ← pow_add, Nat.add_sub_of_le hjn]
  field_simp

omit [Finite F] in
/-- There is exactly one degree-zero monic polynomial, namely one. -/
theorem tsum_monicDegree_zero_real (a : F[X] → ℝ) :
    (∑' f : MonicDegree F 0, a f) = a 1 := by
  let u : MonicDegree F 0 := ⟨1, Polynomial.monic_one, Polynomial.natDegree_one⟩
  have hu (f : MonicDegree F 0) : f = u := by
    apply Subtype.ext
    exact f.prop.1.natDegree_eq_zero.mp f.prop.2
  rw [tsum_eq_single u (fun f hf ↦ (hf (hu f)).elim)]

/-- The regularized degree-zero coefficient is the original weight at one. -/
theorem tsum_regularizedPolynomialWeight_zero (a : F[X] → ℝ) :
    (∑' f : MonicDegree F 0, regularizedPolynomialWeight a f) = a 1 := by
  rw [tsum_regularizedPolynomialWeight]
  simpa using tsum_monicDegree_zero_real a

/-- Subtracting consecutive regularized degree sums recovers the raw coefficient. -/
theorem tsum_regularizedPolynomialWeight_succ_sub (a : F[X] → ℝ) (n : ℕ) :
    (∑' f : MonicDegree F (n + 1), regularizedPolynomialWeight a f) -
      (∑' f : MonicDegree F n, regularizedPolynomialWeight a f) =
        ∑' D : MonicDegree F (n + 1), a D := by
  rw [tsum_regularizedPolynomialWeight, tsum_regularizedPolynomialWeight,
    Finset.sum_range_succ, add_sub_cancel_left]

/-- The coprime Möbius/totient weight for the twin singular series. -/
noncomputable def coprimeMobiusTotientWeight (h f : F[X]) : ℝ :=
  if IsCoprime f h then (moebius f : ℝ) / (polynomialTotient f : ℝ) else 0

/-- Raw degree coefficients of the coprime Möbius/totient series. -/
noncomputable def rawMobiusTotientCoefficient (h : F[X]) (n : ℕ) : ℝ :=
  ∑' f : MonicDegree F n, coprimeMobiusTotientWeight h f

/-- Degree coefficients after division by the monic polynomial zeta denominator. -/
noncomputable def regularizedMobiusTotientCoefficient (h : F[X]) (n : ℕ) : ℝ :=
  ∑' f : MonicDegree F n, regularizedPolynomialWeight (coprimeMobiusTotientWeight h) f

/-- Exact finite convolution identity for the singular-series coefficients. -/
theorem regularizedMobiusTotientCoefficient_eq_sum (h : F[X]) (n : ℕ) :
    regularizedMobiusTotientCoefficient h n =
      ∑ j ∈ Finset.range (n + 1), rawMobiusTotientCoefficient h j :=
  tsum_regularizedPolynomialWeight (coprimeMobiusTotientWeight h) n

/-- The raw coefficient is the consecutive difference of regularized coefficients. -/
theorem regularizedMobiusTotientCoefficient_succ_sub (h : F[X]) (n : ℕ) :
    regularizedMobiusTotientCoefficient h (n + 1) - regularizedMobiusTotientCoefficient h n =
      rawMobiusTotientCoefficient h (n + 1) :=
  tsum_regularizedPolynomialWeight_succ_sub (coprimeMobiusTotientWeight h) n

omit [Finite F] in
/-- The constant raw coefficient is one, including for the zero shift. -/
@[simp] theorem rawMobiusTotientCoefficient_zero (h : F[X]) :
    rawMobiusTotientCoefficient h 0 = 1 := by
  rw [rawMobiusTotientCoefficient, tsum_monicDegree_zero_real]
  simp [coprimeMobiusTotientWeight, isCoprime_one_left]

/-- The constant regularized coefficient is one. -/
@[simp] theorem regularizedMobiusTotientCoefficient_zero (h : F[X]) :
    regularizedMobiusTotientCoefficient h 0 = 1 := by
  rw [regularizedMobiusTotientCoefficient_eq_sum]
  simp

end ChowlaAndTwinPrimeOverFqT
