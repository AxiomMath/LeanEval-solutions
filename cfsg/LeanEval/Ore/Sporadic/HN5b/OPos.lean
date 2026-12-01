module

public import LeanEval.Ore.Sporadic.HN5b.OConjW
public import CFSG.Sporadic.HNOddCore.SixA
import Mathlib.Tactic.IntervalCases

/-!
# Lane images of positive words via the chunked tables, and the group-level reduction to positive words
-/

public section

set_option maxRecDepth 400000

namespace HN5b

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.HNSchreier.Native CFSG.Sporadic.HNOddCore


/-! ### reduction to positive words -/

theorem aJ_inv_eq : aJ⁻¹ = aJ := inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact aJ_sq)

theorem bJ_inv_eq : bJ⁻¹ = bJ * bJ :=
  permJ_injective (by
    rw [map_inv, map_mul, permJ_bJ]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_three]; exact order_parts.2.2.1))

theorem letterJ_zero : letterJ 0 = aJ := by simp only [letterJ]
theorem letterJ_one : letterJ 1 = aJ⁻¹ := by simp only [letterJ]
theorem letterJ_two : letterJ 2 = bJ := by simp only [letterJ]
theorem letterJ_three : letterJ 3 = bJ⁻¹ := by simp only [letterJ]

@[expose] def posL : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0]
  | 2 => [2]
  | 3 => [2, 2]
  | _ => []

@[expose] def posW (w : List ℕ) : List ℕ := (w.map posL).flatten

theorem ev_nil' : ev [] = 1 := by simp [ev]
theorem ev_cons' (l : ℕ) (w : List ℕ) : ev (l :: w) = letterJ l * ev w := by simp [ev]

theorem ev_single (l : ℕ) : ev [l] = letterJ l := by simp [ev]
theorem ev_pair (l m : ℕ) : ev [l, m] = letterJ l * letterJ m := by simp [ev]

theorem ev_posL {l : ℕ} (hl : l < 4) : ev (posL l) = letterJ l := by
  have h0 : posL 0 = [0] := rfl
  have h1 : posL 1 = [0] := rfl
  have h2 : posL 2 = [2] := rfl
  have h3 : posL 3 = [2, 2] := rfl
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [h0, ev_single]
  · rw [h1, ev_single, letterJ_one, letterJ_zero, aJ_inv_eq]
  · rw [h2, ev_single]
  · rw [h3, ev_pair, letterJ_three, letterJ_two, bJ_inv_eq]

theorem ev_posW {w : List ℕ} (hw : ∀ l ∈ w, l < 4) : ev (posW w) = ev w := by
  induction w with
  | nil => simp [posW, ev]
  | cons l w ih =>
    have hl := hw l (by simp)
    have ih' := ih (fun x hx => hw x (by simp [hx]))
    have e : posW (l :: w) = posL l ++ posW w := by simp [posW]
    have e2 : ev (l :: w) = letterJ l * ev w := by simp [ev]
    rw [e, ev_append, ih', ev_posL hl, e2]

theorem posW_pos {w : List ℕ} (hw : ∀ l ∈ w, l < 4) : ∀ l ∈ posW w, l = 0 ∨ l = 2 := by
  intro l hl
  simp only [posW, List.mem_flatten, List.mem_map] at hl
  obtain ⟨_, ⟨c, hc, rfl⟩, hl⟩ := hl
  have := hw c hc
  interval_cases c <;> simp [posL] at hl <;> omega

end HN5b
