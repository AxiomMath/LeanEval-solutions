module

public import CFSG.Monster.B.Pinned.Primes.Program

/-!
# Frame lemmas for register programs

`insStepG` only changes the output register; these lemmas let one append instructions to a
register program (`Ins`) without re-evaluating the prefix.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Monster.B.Primes.Native CFSG.Monster.B.Pinned

/-- The output register of an instruction. -/
def insOut : Ins → ℕ
  | .mu _ _ k => k
  | .iv _ k => k
  | .pwr _ _ k => k

/-- The largest register index mentioned by an instruction. -/
def insMax : Ins → ℕ
  | .mu a b k => max a (max b k)
  | .iv a k => max a k
  | .pwr _ a k => max a k

variable {G : Type*} [Group G]

theorem insStepG_apply_of_ne (r : ℕ → G) (i : Ins) (j : ℕ) (h : insOut i ≠ j) :
    insStepG r i j = r j := by
  cases i <;> simp only [insOut] at h <;> simp only [insStepG, Function.update_apply] <;>
    (rw [if_neg (fun e => h e.symm)])

/-- Registers not written by a program keep their value. -/
theorem foldl_insStepG_of_ne (l : List Ins) (j : ℕ) (h : ∀ i ∈ l, insOut i ≠ j) (s : ℕ → G) :
    l.foldl insStepG s j = s j := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih (fun i' hi' => h i' (List.mem_cons_of_mem _ hi'))]
    exact insStepG_apply_of_ne s i j (h i (List.mem_cons_self))

/-- The result on registers `< N` of a program using only registers `< N` depends only on the
initial values of registers `< N`. -/
theorem foldl_insStepG_congr (N : ℕ) (l : List Ins) (h : ∀ i ∈ l, insMax i < N) (s s' : ℕ → G)
    (hs : ∀ i < N, s i = s' i) : ∀ i < N, l.foldl insStepG s i = l.foldl insStepG s' i := by
  induction l generalizing s s' with
  | nil => exact hs
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons]
    refine ih (fun i' hi' => h i' (List.mem_cons_of_mem _ hi')) _ _ ?_
    have hi := h i (List.mem_cons_self)
    intro x hx
    cases i with
    | mu a b k =>
      simp only [insMax] at hi
      simp only [insStepG, Function.update_apply]
      split_ifs
      · rw [hs a (by omega), hs b (by omega)]
      · exact hs x hx
    | iv a k =>
      simp only [insMax] at hi
      simp only [insStepG, Function.update_apply]
      split_ifs
      · rw [hs a (by omega)]
      · exact hs x hx
    | pwr e a k =>
      simp only [insMax] at hi
      simp only [insStepG, Function.update_apply]
      split_ifs
      · rw [hs a (by omega)]
      · exact hs x hx

end CFSG.LeanEval.Ore.P5A
