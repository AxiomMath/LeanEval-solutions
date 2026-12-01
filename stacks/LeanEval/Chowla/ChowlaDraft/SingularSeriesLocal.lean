import Mathlib
import LeanEval.Chowla.ChallengeDeps
import LeanEval.Chowla.ChowlaDraft.FiniteCounting

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Local factors of the singular series

Norms of monic primes (`‖P‖ = q^deg P > 1`) and the local Euler factor `singularSeriesLocalFactor P h` of the twin-prime singular series: an inverse factor at primes dividing the shift, and a factor quadratically close to one elsewhere. Only finitely many primes divide a nonzero shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable {F : Type*} [Field F] [Finite F]

/-- The prime norm agrees with the frozen polynomial norm. -/
theorem norm_prime_coe (P : primes F) : ‖P‖ = ‖(P : F[X])‖ := by
  rcases P with ⟨P, hmonic, hirred⟩
  rfl

/-- The polynomial norm on a monic prime is its degree power of the field size. -/
theorem norm_prime_eq_pow_natDegree (P : primes F) :
    ‖P‖ = (Nat.card F : ℝ) ^ (P : F[X]).natDegree := by
  rw [norm_prime_coe]
  change ((Ideal.span {(P : F[X])}).cardQuot : ℝ) = _
  rw [cardQuot_span_eq_pow_natDegree P.property.1.ne_zero, Nat.cast_pow]

/-- Every monic prime has norm strictly greater than one. -/
theorem one_lt_norm_prime (P : primes F) : 1 < ‖P‖ := by
  let := Fintype.ofFinite F
  have hcard : 1 < Nat.card F := by
    simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := F))
  have hdeg : 0 < (P : F[X]).natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_irreducible P.property.2)
  rw [norm_prime_eq_pow_natDegree]
  exact one_lt_pow₀ (by exact_mod_cast hcard) hdeg.ne'

/-- The exact local factor occurring in the frozen singular series. -/
noncomputable def singularSeriesLocalFactor (P : primes F) (h : F[X]) : ℝ :=
  (1 - ‖P‖⁻¹ - ‖P‖⁻¹ * indicator (¬ (P : F[X]) ∣ h)) / (1 - ‖P‖⁻¹) ^ 2

/-- A prime divisor of the shift contributes one inverse Euler factor. -/
theorem singularSeriesLocalFactor_of_dvd (P : primes F) {h : F[X]}
    (hP : (P : F[X]) ∣ h) :
    singularSeriesLocalFactor P h = (1 - ‖P‖⁻¹)⁻¹ := by
  have hden : 1 - ‖P‖⁻¹ ≠ 0 :=
    ne_of_gt (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_norm_prime P)))
  simp only [singularSeriesLocalFactor, indicator, hP, not_true_eq_false, ite_false,
    mul_zero, sub_zero]
  field_simp

/-- Away from divisors of the shift, the local factor differs quadratically from one. -/
theorem singularSeriesLocalFactor_of_not_dvd (P : primes F) {h : F[X]}
    (hP : ¬ (P : F[X]) ∣ h) :
    singularSeriesLocalFactor P h = 1 - ((‖P‖ - 1)⁻¹) ^ 2 := by
  have hx : ‖P‖ ≠ 0 := ne_of_gt (lt_trans zero_lt_one (one_lt_norm_prime P))
  have hx1 : ‖P‖ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_norm_prime P))
  have hden : 1 - ‖P‖⁻¹ ≠ 0 :=
    ne_of_gt (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_norm_prime P)))
  simp only [singularSeriesLocalFactor, indicator, hP, not_false_eq_true, ite_true, mul_one]
  field_simp
  ring

/-- Only finitely many monic primes divide a fixed nonzero polynomial. -/
theorem finite_prime_divisors {h : F[X]} (hh : h ≠ 0) :
    {P : primes F | (P : F[X]) ∣ h}.Finite := by
  apply ((finite_monicBounded (F := F) ((Nat.card F : ℝ) ^ h.natDegree)).preimage
    Subtype.val_injective.injOn).subset
  intro P hP
  refine ⟨P.property.1, ?_⟩
  rw [← norm_prime_coe, norm_prime_eq_pow_natDegree]
  apply pow_le_pow_right₀
  · exact_mod_cast (Nat.succ_le_of_lt (Nat.card_pos : 0 < Nat.card F))
  · exact Polynomial.natDegree_le_of_dvd hP hh

end ChowlaAndTwinPrimeOverFqT
