module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DivisorBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Uniform absorption of the square-progression divisor error. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable {F : Type*} [Field F] [Finite F]

/-- The explicit square-progression count is uniformly bounded by every exponent
strictly greater than one half, provided the degree dominates the modulus degree. -/
theorem square_progression_error_le (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : F[X]), M ≠ 0 → ∀ d : ℕ,
      ε * (M.natDegree : ℝ) ≤ (d : ℝ) →
      1 + 2 * ((Nat.card F : ℝ) - 1) * (Nat.card (monicDivisors M) : ℝ) *
          (Nat.card F : ℝ) ^ ((d + 1) / 2) ≤
        C * (Nat.card F : ℝ) ^ ((1 / 2 + α) * (d : ℝ)) := by
  let := Fintype.ofFinite F
  let q : ℝ := Nat.card F
  have hq : 1 < q := by
    change (1 : ℝ) < (Nat.card F : ℝ)
    exact_mod_cast (show 1 < Nat.card F from by
      simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  obtain ⟨D, hD, hdiv⟩ := card_monicDivisors_le_const_rpow (F := F) (α * ε)
    (mul_pos hα hε)
  refine ⟨1 + 2 * (q - 1) * D * q, by positivity, fun M hM d hd ↦ ?_⟩
  change 1 + 2 * (q - 1) * (Nat.card (monicDivisors M) : ℝ) * q ^ ((d + 1) / 2) ≤
    (1 + 2 * (q - 1) * D * q) * q ^ ((1 / 2 + α) * (d : ℝ))
  have htau : (Nat.card (monicDivisors M) : ℝ) ≤ D * q ^ (α * (d : ℝ)) := by
    refine (hdiv M hM).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by nlinarith [hd])
  have hceil : (((d + 1) / 2 : ℕ) : ℝ) ≤ (d : ℝ) / 2 + 1 := by
    have hn : 2 * ((d + 1) / 2) ≤ d + 1 := by omega
    have hr : (2 : ℝ) * (((d + 1) / 2 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hn
    linarith
  have hpow : q ^ ((d + 1) / 2) ≤ q ^ ((d : ℝ) / 2 + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq.le hceil
  have hone : 1 ≤ q ^ ((1 / 2 + α) * (d : ℝ)) :=
    Real.one_le_rpow hq.le (by positivity)
  have hmul : (Nat.card (monicDivisors M) : ℝ) * q ^ ((d + 1) / 2) ≤
      D * q * q ^ ((1 / 2 + α) * (d : ℝ)) := by
    calc
      _ ≤ (D * q ^ (α * (d : ℝ))) * q ^ ((d : ℝ) / 2 + 1) :=
        mul_le_mul htau hpow (by positivity) (by positivity)
      _ = D * q * q ^ ((1 / 2 + α) * (d : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hq0]
        have he : α * (d : ℝ) + ((d : ℝ) / 2 + 1) =
            1 + (1 / 2 + α) * (d : ℝ) := by ring
        rw [he, Real.rpow_add hq0, Real.rpow_one]
        ring
  have hscaled := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * (q - 1) by positivity)
  nlinarith

end ChowlaAndTwinPrimeOverFqT
