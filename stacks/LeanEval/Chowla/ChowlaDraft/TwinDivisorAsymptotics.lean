import Mathlib
import LeanEval.Chowla.ChowlaDraft.RegularizedEulerIdentity
import LeanEval.Chowla.ChowlaDraft.SingularCoefficientDecay
import LeanEval.Chowla.ChowlaDraft.WeightedTwinDivisorSplit

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Weighted twin asymptotics from divisor decomposition

Combining the exact divisor decomposition, coefficient decay and Euler-product identification with explicit small- and large-modulus error estimates to obtain the weighted twin-prime asymptotic with the frozen singular series.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Filter Asymptotics
open scoped Polynomial BigOperators

/-- Scaling a decaying sequence sampled at a linear floor cutoff preserves its
expected exponential rate, with a fixed loss from the floor error. -/
theorem isBigO_scaled_nat_floor {q κ β : ℝ} (hq : 1< q) (hκ : 0<κ) (hβ : 0≤β)
    {a : ℕ → ℝ} (ha : a =O[atTop] (fun n : ℕ => q^(-β*(n : ℝ)))) :
    (fun d : ℕ => q^d*a ⌊κ*(d : ℝ)⌋₊) =O[atTop]
      (fun d : ℕ => q^((1-β*κ)*(d : ℝ))) := by
  have hq0 : 0< q := zero_lt_one.trans hq
  have hc := ha.comp_tendsto (tendsto_nat_floor_mul_atTop κ hκ)
  have hm := (isBigO_refl (fun d : ℕ => q^d) atTop).mul hc
  apply hm.trans
  apply IsBigO.of_bound (q^β)
  filter_upwards [] with d
  simp only [Function.comp_apply, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg hq0.le _) (Real.rpow_nonneg hq0.le _)),
    abs_of_nonneg (Real.rpow_nonneg hq0.le _)]
  rw [← Real.rpow_natCast q d, ← Real.rpow_add hq0]
  calc
    _ ≤ q^(β+(1-β*κ)*(d : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      have hf := Nat.lt_floor_add_one (κ*(d : ℝ))
      have hh := mul_le_mul_of_nonneg_left (le_of_lt hf) hβ
      nlinarith
    _ = _ := Real.rpow_add hq0 _ _

/-- Decreasing the saving exponent enlarges the real exponential error scale. -/
theorem isBigO_rpow_saving_mono {q a b : ℝ} (hq : 1< q) (hba : b≤ a) :
    (fun d : ℕ => q^((1-a)*(d : ℝ))) =O[atTop]
      (fun d : ℕ => q^((1-b)*(d : ℝ))) := by
  apply IsBigO.of_bound'
  filter_upwards [] with d
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg d)

/-- A linear floor cutoff of slope at most one fits the degree interval. -/
theorem nat_floor_mul_le_self {κ : ℝ} (hκ : 0≤κ) (hκ1 : κ≤1) (d : ℕ) :
    ⌊κ*(d : ℝ)⌋₊ ≤ d := by
  have h := (Nat.floor_le (mul_nonneg hκ (Nat.cast_nonneg d))).trans
    (mul_le_mul_of_nonneg_right hκ1 (Nat.cast_nonneg d))
  simpa only [one_mul, Nat.cast_le] using h

variable {F : Type*} [Field F] [Finite F]

/-- The small-modulus discrepancy sum at a linear floor cutoff. -/
noncomputable def twinSmallDivisorError (κ : ℝ) (h : F[X]) (d : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (⌊κ*(d : ℝ)⌋₊+1), twinDivisorDegreeError d h k

/-- The remaining large-modulus contribution at a linear floor cutoff. -/
noncomputable def twinLargeDivisorTerm (κ : ℝ) (h : F[X]) (d : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico (⌊κ*(d : ℝ)⌋₊+1) (d+1), twinDivisorDegreeTerm d h k

/-- The exact divisor decomposition and coefficient decay give a weighted twin
asymptotic from explicit small- and large-modulus error estimates. All saving
exponents are chosen before the nonzero shift. -/
theorem weighted_twin_asymptotic_of_divisor_errors {κ δsmall δlarge : ℝ}
    (hκ : 0<κ) (hκ1 : κ≤1) (hsmall : 0<δsmall) (hlarge : 0<δlarge)
    (hsmall_error : ∀ h : F[X], h≠0 → twinSmallDivisorError κ h =O[atTop]
      (fun d : ℕ => (Nat.card F : ℝ)^((1-δsmall)*(d : ℝ))))
    (hlarge_error : ∀ h : F[X], h≠0 → twinLargeDivisorTerm κ h =O[atTop]
      (fun d : ℕ => (Nat.card F : ℝ)^((1-δlarge)*(d : ℝ)))) :
    ∃ δ : ℝ, 0<δ ∧ ∀ h : F[X], h≠0 →
      (fun d : ℕ => (Submission.ChowlaAndTwinPrimeOverFqT.weightedTwinCount d h : ℝ) -
        (∑' n, regularizedMobiusTotientCoefficient h n)*(Nat.card F : ℝ)^d) =O[atTop]
          (fun d : ℕ => (Nat.card F : ℝ)^((1-δ)*(d : ℝ))) := by
  let q : ℝ := Nat.card F
  have hq : 1< q := by
    let := Fintype.ofFinite F
    dsimp [q]
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card (α := F)
  let δ := min (κ/2) (min δsmall δlarge)
  have hδ : 0<δ := lt_min (by positivity) (lt_min hsmall hlarge)
  have hδcoeff : δ≤(1/2 : ℝ)*κ := by
    have ht : δ≤κ/2 := min_le_left _ _
    linarith
  have hδsmall : δ≤δsmall := (min_le_right _ _).trans (min_le_left _ _)
  have hδlarge : δ≤δlarge := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, fun h hh => ?_⟩
  let c := ∑' n, regularizedMobiusTotientCoefficient h n
  let a : ℕ → ℝ := fun N =>
    (∑ n ∈ Finset.range (N+1), (n : ℝ)*rawMobiusTotientCoefficient h n)+c
  have hcoef : a =O[atTop] (fun n : ℕ => q^(-(1/2 : ℝ)*(n : ℝ))) :=
    (weighted_rawMobiusTotientCoefficient_isLittleO hh (by norm_num : (0 : ℝ)<1/2)
      (by norm_num : (1/2 : ℝ)<1)).isBigO
  have hscaled := (isBigO_scaled_nat_floor hq hκ (by norm_num : (0 : ℝ)≤1/2) hcoef).trans
    (isBigO_rpow_saving_mono hq hδcoeff)
  have hs := (hsmall_error h hh).trans (isBigO_rpow_saving_mono hq hδsmall)
  have hl := (hlarge_error h hh).trans (isBigO_rpow_saving_mono hq hδlarge)
  have heq (d : ℕ) :
      (Submission.ChowlaAndTwinPrimeOverFqT.weightedTwinCount d h : ℝ)-c*q^d =
        -(q^d*a ⌊κ*(d : ℝ)⌋₊)-twinSmallDivisorError κ h d-twinLargeDivisorTerm κ h d := by
    rw [weightedTwinCount_eq_main_error_large d _ (nat_floor_mul_le_self hκ.le hκ1 d) h]
    dsimp [a, q, twinSmallDivisorError, twinLargeDivisorTerm]
    ring
  refine ((hscaled.neg_left.sub hs).sub hl).congr_left (fun d => ?_)
  exact (heq d).symm

/-- An explicit Euler-product identification replaces the coefficient sum by the
frozen singular series. The two arithmetic error estimates remain hypotheses. -/
theorem weighted_twin_asymptotic_of_divisor_errors_of_euler {κ δsmall δlarge : ℝ}
    (hκ : 0<κ) (hκ1 : κ≤1) (hsmall : 0<δsmall) (hlarge : 0<δlarge)
    (hsmall_error : ∀ h : F[X], h≠0 → twinSmallDivisorError κ h =O[atTop]
      (fun d : ℕ => (Nat.card F : ℝ)^((1-δsmall)*(d : ℝ))))
    (hlarge_error : ∀ h : F[X], h≠0 → twinLargeDivisorTerm κ h =O[atTop]
      (fun d : ℕ => (Nat.card F : ℝ)^((1-δlarge)*(d : ℝ))))
    (heuler : ∀ h : F[X], h≠0 → (∑' n, regularizedMobiusTotientCoefficient h n)=𝔖_q h) :
    ∃ δ : ℝ, 0<δ ∧ ∀ h : F[X], h≠0 →
      (fun d : ℕ => (Submission.ChowlaAndTwinPrimeOverFqT.weightedTwinCount d h : ℝ) -
        𝔖_q h*(Nat.card F : ℝ)^d) =O[atTop]
          (fun d : ℕ => ((Nat.card F : ℝ)^d)^(1-δ)) := by
  obtain ⟨δ, hδ, hb⟩ := weighted_twin_asymptotic_of_divisor_errors hκ hκ1 hsmall hlarge
    hsmall_error hlarge_error
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have ht := hb h hh
  rw [heuler h hh] at ht
  convert ht using 1
  funext d
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-- The checked Euler identity identifies the main constant with the frozen singular
series. Only the two explicit arithmetic error estimates remain hypotheses. -/
theorem weighted_twin_asymptotic_of_divisor_errors_singularSeries {κ δsmall δlarge : ℝ}
    (hκ : 0<κ) (hκ1 : κ≤1) (hsmall : 0<δsmall) (hlarge : 0<δlarge)
    (hsmall_error : ∀ h : F[X], h≠0 → twinSmallDivisorError κ h =O[atTop]
      (fun d : ℕ => (Nat.card F : ℝ)^((1-δsmall)*(d : ℝ))))
    (hlarge_error : ∀ h : F[X], h≠0 → twinLargeDivisorTerm κ h =O[atTop]
      (fun d : ℕ => (Nat.card F : ℝ)^((1-δlarge)*(d : ℝ)))) :
    ∃ δ : ℝ, 0<δ ∧ ∀ h : F[X], h≠0 →
      (fun d : ℕ => (Submission.ChowlaAndTwinPrimeOverFqT.weightedTwinCount d h : ℝ) -
        𝔖_q h*(Nat.card F : ℝ)^d) =O[atTop]
          (fun d : ℕ => ((Nat.card F : ℝ)^d)^(1-δ)) := by
  exact weighted_twin_asymptotic_of_divisor_errors_of_euler hκ hκ1 hsmall hlarge
    hsmall_error hlarge_error (fun h hh => tsum_regularizedMobiusTotientCoefficient_eq_singularSeries hh)

end ChowlaAndTwinPrimeOverFqT
