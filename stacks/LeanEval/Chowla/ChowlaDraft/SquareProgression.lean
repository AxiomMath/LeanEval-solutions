module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.SquareProgressionCount
public import LeanEval.Chowla.ChowlaDraft.SquareProgressionSaving

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Square values in a progression

Proposition 4.2 of Sawin-Shusterman: a uniform-in-degree bound on the number of square values in a polynomial arithmetic progression, with arbitrary shift and no squarefree assumption.
-/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

/-- Proposition 4.2, with a uniform bound for all degrees. The shift is arbitrary,
and neither polynomial needs to be squarefree. -/
theorem square_value_progression_bound {F : Type*} [Field F] [Finite F]
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (d : ℕ) (M A a : F[X]), M.Monic → A.Monic →
      ε*((M.natDegree : ℝ)+(A.natDegree : ℝ)) ≤ d →
      ((squareValueProgression d M A a).ncard : ℝ) ≤
        C*(Nat.card F : ℝ)^((1/2+α)*(d : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := square_progression_error_le (F := F) α ε hα hε
  refine ⟨C, hC, ?_⟩
  intro d M A a hM hA hd
  have hdeg : ε*(M.natDegree : ℝ) ≤ d := by
    have h0 : 0 ≤ (A.natDegree : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hc : 1 ≤ Nat.card F := Nat.card_pos
  have hcount := (Nat.cast_le (α := ℝ)).mpr
    (card_square_value_progression_le d hM hA.ne_zero a)
  push_cast [Nat.cast_sub hc] at hcount
  exact hcount.trans (hbound M hM.ne_zero d hdeg)

end ChowlaAndTwinPrimeOverFqT
