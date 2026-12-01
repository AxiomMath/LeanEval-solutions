import Mathlib
import LeanEval.Chowla.ChowlaDraft.PrimeWeightedBound
import LeanEval.Chowla.ChowlaDraft.ReciprocalCancellation
import LeanEval.Chowla.ChowlaDraft.TwinSmallDivisorBound
import LeanEval.Chowla.ChowlaDraft.WeightedTwinInterface

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Twin primes from the primitive character bound

Deduces the weighted twin prime asymptotic and Theorem 1.1 from the primitive-case bound.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial Submonoid Filter Asymptotics
open scoped Polynomial BigOperators

section Generic
variable {F : Type*} [Field F] [Fintype F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- The primitive short-character premise suffices for the weighted twin estimate
at the exact benchmark threshold; corrected reciprocal cancellation is proved. -/
theorem weighted_twin_asymptotic_of_primitive {A₀ : ℝ} (hA₀ : 1≤ A₀)
    (hshort : PrimitiveQuadraticShortBound F A₀) (hp : Odd p)
    (hq : (685090 : ℝ)*(p : ℝ)^2< Nat.card F) :
    ∃ δ : ℝ, 0<δ ∧ ∀ h : F[X], h≠0 →
      (fun d : ℕ => (Submission.ChowlaAndTwinPrimeOverFqT.weightedTwinCount d h : ℝ) -
        𝔖_q h*(Nat.card F : ℝ)^d) =O[atTop]
          (fun d : ℕ => ((Nat.card F : ℝ)^d)^(1-δ)) := by
  have hpone : (1 : ℝ)≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h128 : (128 : ℝ)≤ Nat.card F := by nlinarith
  have hrec := polynomialCorrectedReciprocalMobiusBound F h128
  obtain ⟨δsmall,hsmall,hse⟩ :=
    exists_twinSmallDivisor_saving_of_benchmark_card_of_primitive hA₀ hshort hrec hp hq
  obtain ⟨δlarge,hlarge,hle⟩ :=
    exists_twinLargeDivisor_saving_of_benchmark_card_of_primitive hA₀ hshort hp hq
  have hω := twinOmega_lt_one_div_thirtyTwo
  have hden : 0<2-twinOmega := by linarith
  have hκ : 0<(1 : ℝ)/(2-twinOmega) := one_div_pos.mpr hden
  have hκ1 : (1 : ℝ)/(2-twinOmega)≤1 := (div_le_one hden).mpr (by linarith)
  exact weighted_twin_asymptotic_of_divisor_errors_singularSeries hκ hκ1 hsmall hlarge hse hle

end Generic

section Galois
variable {p n : ℕ} [Fact p.Prime]
noncomputable local instance primitiveTwinFintype : Fintype (GaloisField p n) := Fintype.ofFinite _

/-- The exact frozen Theorem 1.1 conclusion, conditional only on primitive short
quadratic-character cancellation; the saving precedes every nonzero shift. -/
theorem theorem_1_1_of_primitive {A₀ : ℝ} (hA₀ : 1≤ A₀)
    (hshort : PrimitiveQuadraticShortBound (GaloisField p n) A₀)
    (hp : Odd p) (hq : p^n > 685090*p^2) :
    ∃ ε > (0 : ℝ), ∀ h ≠ 0,
      (fun X : powers (p^n) ↦ Set.ncard {f | ‖f‖ = X ∧ f ∈ primes (GaloisField p n) ∧
        f+h ∈ primes (GaloisField p n)} -
        𝔖_q h*X/(Real.logb (p^n) X)^2) =O[Filter.atTop]
          (fun X : powers (p^n) ↦ (X : ℝ)^(1-ε)) := by
  have hqone : 1< p^n := Submission.ChowlaAndTwinPrimeOverFqT.one_lt_fieldSize_of_twin hq
  have hcard : (685090 : ℝ)*(p : ℝ)^2< Nat.card (GaloisField p n) := by
    rw [Submission.ChowlaAndTwinPrimeOverFqT.card_galoisField_of_one_lt hqone]
    exact_mod_cast hq
  apply Submission.ChowlaAndTwinPrimeOverFqT.twinPrime_of_weighted_estimate hqone
  obtain ⟨δ,hδ,hb⟩ := weighted_twin_asymptotic_of_primitive hA₀ hshort hp hcard
  exact ⟨δ,hδ,fun h hh => by
    simpa only [Submission.ChowlaAndTwinPrimeOverFqT.card_galoisField_of_one_lt hqone] using hb h hh⟩

end Galois
end ChowlaAndTwinPrimeOverFqT
