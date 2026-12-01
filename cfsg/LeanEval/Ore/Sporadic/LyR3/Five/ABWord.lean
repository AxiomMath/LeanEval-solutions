module

public import LeanEval.Ore.Sporadic.LyR3.Five.ABKit

/-!
# Ly 5A: word combinators over the `A, B, V` alphabet
-/

public section

namespace CFSG.LeanEval.Ore.LyR3.AB

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

/-- inverse word -/
@[expose] def invW (w : List Int) : List Int := (w.reverse).map (fun l => -l)

/-- commutator word `[a, b] = a b a⁻¹ b⁻¹` -/
@[expose] def cwW (a b : List Int) : List Int := a ++ b ++ invW a ++ invW b

/-- `n`-fold repetition -/
@[expose] def repW (w : List Int) (n : ℕ) : List Int := (List.replicate n w).flatten

/-- all letters valid -/
@[expose] def VW (w : List Int) : Prop := ∀ l ∈ w, l ∈ validL

theorem neg_valid {l : Int} (hl : l ∈ validL) : -l ∈ validL := by
  have hl' : l = 1 ∨ l = -1 ∨ l = 2 ∨ l = -2 ∨ l = 3 ∨ l = -3 ∨ l = 4 ∨ l = -4 ∨ l = 5 ∨ l = -5 ∨
      l = 6 ∨ l = -6 := by simpa [validL] using hl
  rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [validL]

theorem VW_append {a b : List Int} (ha : VW a) (hb : VW b) : VW (a ++ b) := by
  intro l hl
  rcases List.mem_append.1 hl with h | h
  · exact ha l h
  · exact hb l h

theorem VW_invW {w : List Int} (h : VW w) : VW (invW w) := by
  intro l hl
  simp only [invW, List.mem_map, List.mem_reverse] at hl
  obtain ⟨m, hm, rfl⟩ := hl
  exact neg_valid (h m hm)

theorem VW_repW {w : List Int} (h : VW w) (n : ℕ) : VW (repW w n) := by
  induction n with
  | zero => intro l hl; simp [repW] at hl
  | succ n ih =>
    have : repW w (n + 1) = w ++ repW w n := by simp [repW, List.replicate_succ]
    rw [this]
    exact VW_append h ih

theorem evJ_invW {w : List Int} (h : VW w) : evJ (invW w) = (evJ w)⁻¹ := by
  induction w with
  | nil => simp [invW, evJ]
  | cons l w ih =>
    have hl : l ∈ validL := h l (List.mem_cons_self ..)
    have hw : VW w := fun m hm => h m (List.mem_cons_of_mem _ hm)
    have e : invW (l :: w) = invW w ++ [-l] := by simp [invW]
    rw [e, evJ_append, ih hw]
    have : evJ (l :: w) = lv l * evJ w := by simp [evJ]
    rw [this, mul_inv_rev]
    simp [evJ, lv_neg hl]

theorem evJ_repW (w : List Int) (n : ℕ) : evJ (repW w n) = evJ w ^ n := by
  induction n with
  | zero => simp [repW, evJ]
  | succ n ih =>
    have : repW w (n + 1) = w ++ repW w n := by simp [repW, List.replicate_succ]
    rw [this, evJ_append, ih, pow_succ']

theorem evJ_cwW {a b : List Int} (ha : VW a) (hb : VW b) :
    evJ (cwW a b) = evJ a * evJ b * (evJ a)⁻¹ * (evJ b)⁻¹ := by
  simp only [cwW, evJ_append, evJ_invW ha, evJ_invW hb, mul_assoc]

theorem VW_cwW {a b : List Int} (ha : VW a) (hb : VW b) : VW (cwW a b) :=
  VW_append (VW_append (VW_append ha hb) (VW_invW ha)) (VW_invW hb)

end CFSG.LeanEval.Ore.LyR3.AB
