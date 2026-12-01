module

public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.ONanD.Rep

/-!
# O'Nan: the representative as a word in the FixKit letters
-/

public section

namespace CFSG.LeanEval.Ore.ONanD

open CFSG.Sporadic.ON FixKit.ONJ

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 20000

/-- inverse word: reverse and flip the low bit of every letter -/
@[expose] def invW (w : List ℕ) : List ℕ := (w.reverse).map fun l => l ^^^ 1

/-- the word of `rep i` -/
@[expose] def repWd (i : Fin 30) : List ℕ := Utab i ++ Vtab i ++ invW (Utab i) ++ invW (Vtab i)

theorem letterJ_xor {l : ℕ} (hl : l < 4) : letterJ (l ^^^ 1) = (letterJ l)⁻¹ := by
  interval_cases l
  · show letterJ 1 = (letterJ 0)⁻¹
    rfl
  · show letterJ 0 = (letterJ 1)⁻¹
    show ga = (ga⁻¹)⁻¹
    rw [inv_inv]
  · show letterJ 3 = (letterJ 2)⁻¹
    rfl
  · show letterJ 2 = (letterJ 3)⁻¹
    show gb = (gb⁻¹)⁻¹
    rw [inv_inv]

theorem evalWord_append (a b : List ℕ) : evalWord (a ++ b) = evalWord a * evalWord b := by
  simp [evalWord]

theorem evalWord_invW {w : List ℕ} (hw : ∀ l ∈ w, l < 4) : evalWord (invW w) = (evalWord w)⁻¹ := by
  induction w with
  | nil => simp [invW, evalWord]
  | cons l w ih =>
    have hl : l < 4 := hw l (List.mem_cons_self)
    have ih' := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have : invW (l :: w) = invW w ++ [l ^^^ 1] := by simp [invW]
    rw [this, evalWord_append, ih']
    simp [evalWord, letterJ_xor hl, mul_inv_rev]

theorem Utab_lt (i : Fin 30) : ∀ l ∈ Utab i, l < 4 := by revert i; decide
theorem Vtab_lt (i : Fin 30) : ∀ l ∈ Vtab i, l < 4 := by revert i; decide

theorem repW_lt (i : Fin 30) : ∀ l ∈ repWd i, l < 4 := by
  intro l hl
  have hU := Utab_lt i
  have hV := Vtab_lt i
  have hi : ∀ w : List ℕ, (∀ l ∈ w, l < 4) → ∀ l ∈ invW w, l < 4 := by
    intro w hw l hl
    simp only [invW, List.mem_map, List.mem_reverse] at hl
    obtain ⟨x, hx, rfl⟩ := hl
    have := hw x hx
    interval_cases x <;> decide
  simp only [repWd, List.mem_append] at hl
  rcases hl with ((h | h) | h) | h
  · exact hU l h
  · exact hV l h
  · exact hi _ hU l h
  · exact hi _ hV l h

theorem rep_eq_word (i : Fin 30) : rep i = evalWord (repWd i) := by
  simp only [repWd, evalWord_append, evalWord_invW (Utab_lt i), evalWord_invW (Vtab_lt i), rep, mul_assoc]

end CFSG.LeanEval.Ore.ONanD
