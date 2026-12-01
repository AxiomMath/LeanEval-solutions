module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Exact finite Fourier completion of reciprocal residue sums

Characters are taken on the additive quotient itself. No nontriviality or
primitivity assumption is needed, including for the trivial quotient.
-/

namespace ChowlaAndTwinPrimeOverFqT

open scoped BigOperators Classical

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Finite character orthogonality with the normalization visible. -/
theorem finite_character_indicator (a : G) :
    (if a = 0 then (1 : ℂ) else 0) =
      (Fintype.card G : ℂ)⁻¹ * ∑ ψ : AddChar G ℂ, ψ a := by
  rw [AddChar.sum_apply_eq_ite]
  split_ifs <;> simp [Fintype.card_ne_zero]

/-- Complete a weighted finite sum over an additive coset. -/
theorem weighted_coset_fourier {α : Type*} [Fintype α]
    (H : AddSubgroup G) (x : α → G) (w : α → ℂ) (b : G) :
    (∑ a : α, if x a - b ∈ H then w a else 0) =
      (Fintype.card (G ⧸ H) : ℂ)⁻¹ *
        ∑ ψ : AddChar (G ⧸ H) ℂ,
          ψ (-(QuotientAddGroup.mk b : G ⧸ H)) *
            ∑ a : α, w a * ψ (QuotientAddGroup.mk (x a)) := by
  classical
  have hind (a : α) :
      (if x a - b ∈ H then w a else 0) =
        (Fintype.card (G ⧸ H) : ℂ)⁻¹ *
          ∑ ψ : AddChar (G ⧸ H) ℂ,
            ψ (-(QuotientAddGroup.mk b : G ⧸ H)) *
              (w a * ψ (QuotientAddGroup.mk (x a))) := by
    have heq : (QuotientAddGroup.mk (x a - b) : G ⧸ H) = 0 ↔ x a - b ∈ H := by
      exact QuotientAddGroup.eq_zero_iff _
    calc
      _ = w a * (if (QuotientAddGroup.mk (x a - b) : G ⧸ H) = 0 then 1 else 0) := by
        simp only [heq]
        split_ifs <;> simp
      _ = w a * ((Fintype.card (G ⧸ H) : ℂ)⁻¹ *
          ∑ ψ : AddChar (G ⧸ H) ℂ, ψ (QuotientAddGroup.mk (x a - b))) := by
        rw [AddChar.sum_apply_eq_ite]
        split_ifs <;> simp [Fintype.card_ne_zero]
      _ = _ := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ψ _
        rw [QuotientAddGroup.mk_sub H, sub_eq_add_neg, AddChar.map_add_eq_mul]
        ring
  simp_rw [hind]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro ψ _
  rw [Finset.mul_sum]

/-- Fourier completion for a reciprocal map on the units of a finite ring. -/
theorem weighted_reciprocal_coset_fourier {R : Type*} [CommRing R] [Fintype R]
    (H : AddSubgroup R) (a b : R) (w : Rˣ → ℂ) :
    (∑ u : Rˣ, if (↑u⁻¹ : R) * a - b ∈ H then w u else 0) =
      (Fintype.card (R ⧸ H) : ℂ)⁻¹ *
        ∑ ψ : AddChar (R ⧸ H) ℂ,
          ψ (-(QuotientAddGroup.mk b : R ⧸ H)) *
            ∑ u : Rˣ, w u * ψ (QuotientAddGroup.mk ((↑u⁻¹ : R) * a)) :=
  weighted_coset_fourier H (fun u : Rˣ => (↑u⁻¹ : R) * a) w b

/-- Complete reciprocal additive sum, with invertibility enforced by the index. -/
def completeKloostermanSum {R : Type*} [CommRing R] [Fintype R]
    (ψ : AddChar R ℂ) (a b : R) : ℂ :=
  ∑ u : Rˣ, ψ (a * (↑u⁻¹ : R) + b * (u : R))

/-- The trivial additive character has a large complete sum; it must be separated. -/
@[simp] theorem completeKloostermanSum_trivial {R : Type*} [CommRing R] [Fintype R]
    (a b : R) : completeKloostermanSum (0 : AddChar R ℂ) a b = Fintype.card Rˣ := by
  simp [completeKloostermanSum]

/-- Over a field the trivial-character sum is exactly one less than its size. -/
@[simp] theorem completeKloostermanSum_trivial_field {K : Type*} [Field K] [Fintype K]
    (a b : K) : completeKloostermanSum (0 : AddChar K ℂ) a b =
      (Fintype.card K - 1 : ℕ) := by
  classical
  rw [completeKloostermanSum_trivial, Fintype.card_units]

end
end ChowlaAndTwinPrimeOverFqT
