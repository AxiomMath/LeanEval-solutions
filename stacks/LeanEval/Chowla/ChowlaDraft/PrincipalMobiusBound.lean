import Mathlib
import LeanEval.Chowla.ChowlaDraft.SupportedPolynomialCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Möbius sums for principal characters

Defines `principalMobiusDegreeSum M d`, the degree-`d` Möbius sum restricted to polynomials coprime to `M`, with recursions and a bound.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
variable {F : Type*} [Field F] [Finite F]

/-- The principal-character Möbius coefficient, with the original modulus retained. -/
noncomputable def principalMobiusDegreeSum (M : F[X]) (d : ℕ) : ℝ :=
  ∑' f : MonicDegree F d, if IsCoprime f.val M then (moebius f.val : ℝ) else 0

/-- Undo the norm normalization in the progression coefficient. -/
theorem principalMobiusDegreeSum_eq_raw (M : F[X]) (d : ℕ) :
    principalMobiusDegreeSum M d =
      (Nat.card F : ℝ)^d * rawPrimeProgressionCoefficient M d := by
  have hq : (Nat.card F : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := F)).ne'
  rw [rawPrimeProgressionCoefficient_eq, Real.rpow_neg (by positivity), Real.rpow_natCast]
  simp only [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq), one_mul]
  rfl

/-- The principal coefficient is the first difference of supported-polynomial counts.
This includes all repeated prime factors of the original modulus. -/
theorem principalMobiusDegreeSum_succ (M : F[X]) (d : ℕ) :
    principalMobiusDegreeSum M (d+1) =
      (Nat.card (SupportedMonicDegree M (d+1)) : ℝ) -
        Nat.card F * (Nat.card (SupportedMonicDegree M d) : ℝ) := by
  rw [principalMobiusDegreeSum_eq_raw, rawPrimeProgressionCoefficient_succ,
    card_supportedMonicDegree_eq, card_supportedMonicDegree_eq, pow_succ]
  ring

@[simp] theorem principalMobiusDegreeSum_zero (M : F[X]) :
    principalMobiusDegreeSum M 0 = 1 := by
  let : Fintype (MonicDegree F 0) := Fintype.ofFinite _
  have he (f : MonicDegree F 0) : f.val=1 := f.property.1.natDegree_eq_zero.mp f.property.2
  simp only [principalMobiusDegreeSum, tsum_fintype, he, isCoprime_one_left,
    ite_true, moebius_one, Int.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card, card_monic_natDegree]
  simp

/-- The principal-character sum is subexponential, uniformly in every nonzero modulus.
No Riemann hypothesis or cancellation estimate is used. -/
theorem principalMobiusDegreeSum_le (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0< C ∧ ∀ M : F[X], M≠0 → ∀ d : ℕ,
      ‖principalMobiusDegreeSum M d‖ ≤
        C*(Nat.card F : ℝ)^(η*((M.natDegree : ℝ)+d)) := by
  have hq : (1 : ℝ)< Nat.card F := by
    let := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 := zero_lt_one.trans hq
  obtain ⟨C,hC,hb⟩ := card_supportedMonicDegree_le (F := F) η hη
  refine ⟨max 1 (C*(1+Nat.card F)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun M hM d => ?_⟩
  cases d with
  | zero =>
    rw [principalMobiusDegreeSum_zero, norm_one]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (Real.one_le_rpow hq.le (by positivity))
  | succ d =>
    have hm : (Nat.card F : ℝ)^(η*((M.natDegree : ℝ)+d)) ≤
        (Nat.card F : ℝ)^(η*((M.natDegree : ℝ)+(d+1))) :=
      Real.rpow_le_rpow_of_exponent_le hq.le (by nlinarith)
    have hd := hb M hM d
    have hs := hb M hM (d+1)
    rw [principalMobiusDegreeSum_succ]
    calc
      _ ≤ (Nat.card (SupportedMonicDegree M (d+1)) : ℝ) +
          Nat.card F * (Nat.card (SupportedMonicDegree M d) : ℝ) := by
        simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), norm_mul] using
          norm_sub_le (Nat.card (SupportedMonicDegree M (d+1)) : ℝ)
            ((Nat.card F : ℝ)*(Nat.card (SupportedMonicDegree M d) : ℝ))
      _ ≤ C*(Nat.card F : ℝ)^(η*((M.natDegree : ℝ)+(d+1))) +
          Nat.card F*(C*(Nat.card F : ℝ)^(η*((M.natDegree : ℝ)+(d+1)))) := by
        push_cast at hs ⊢
        exact add_le_add hs (mul_le_mul_of_nonneg_left
          (hd.trans (mul_le_mul_of_nonneg_left hm hC.le)) hq0.le)
      _ = (C*(1+Nat.card F))*(Nat.card F : ℝ)^(η*((M.natDegree : ℝ)+(d+1))) := by ring
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hq0.le _)

end ChowlaAndTwinPrimeOverFqT
