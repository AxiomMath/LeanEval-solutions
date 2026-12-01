module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupRetainedTail

@[expose] public section

/-! Local strict overlap inequalities imply the Nielsen syllable-length bound. -/
namespace Submission.NielsenWordLength

open FreeGroup
open Submission.FreeGroupTurnScore
open Submission.FreeGroupCancellationLength
open Submission.FreeGroupRetainedTail

variable {α : Type*} [DecidableEq α]

abbrev Compatible (a b : Letter) : Prop := a.1 = b.1 → a.2 = b.2

def incoming (f : Letter → FreeGroup α) (l : List Letter) (a : Letter) : ℕ :=
  match l.getLast? with
  | none => 0
  | some b => cancellation (f b) (f a)

variable (f : Letter → FreeGroup α)
    (hne : ∀ a, f a ≠ 1)
    (hpair : ∀ a b, Compatible a b →
      2 * cancellation (f a) (f b) ≤ length (f a) ∧
      2 * cancellation (f a) (f b) ≤ length (f b))
    (htriple : ∀ a b c, Compatible a b → Compatible b c →
      cancellation (f a) (f b) + cancellation (f b) (f c) < length (f b))

include hne hpair htriple

/-- All but the final syllable retain at least one letter each. The last
syllable retains precisely its suffix after the preceding overlap. -/
theorem product_tail (l : List Letter) (a : Letter)
    (hred : IsReduced (l ++ [a])) :
    ∃ p : List (α × Bool),
      ((l ++ [a]).map f).prod.toWord = p ++ (f a).toWord.drop (incoming f l a) ∧
      l.length ≤ p.length := by
  induction l using List.reverseRecOn generalizing a with
  | nil => exact ⟨[], by simp [incoming], by simp⟩
  | append_singleton l b ih =>
    have hprev : IsReduced (l ++ [b]) := hred.infix ⟨[], [a], by simp⟩
    obtain ⟨p, hp, hlen⟩ := ih b hprev
    have hba : Compatible b a := by
      have hh : IsReduced [b, a] := hred.infix ⟨l, [], by simp [List.append_assoc]⟩
      exact (List.isChain_cons_cons.mp hh).1
    have hroom : incoming f l b + cancellation (f b) (f a) < length (f b) := by
      cases hl : l.getLast? with
      | none =>
        have hn : 0 < length (f b) := by
          exact Nat.pos_of_ne_zero (fun h => hne b ((length_eq_zero_iff (f b)).mp h))
        have hb := (hpair b a hba).1
        simp only [incoming, hl, zero_add]
        omega
      | some c =>
        have hcb : Compatible c b :=
          (List.isChain_append.mp hprev).2.2 c hl b (by simp)
        simpa only [incoming, hl] using htriple c b a hcb hba
    have hpred : IsReduced (p ++ (f b).toWord.drop (incoming f l b)) := by
      rw [← hp]
      exact isReduced_toWord
    obtain ⟨m, hm, hmr, he, hmlen⟩ := extend_retained_tail (f b) (f a) p
      (incoming f l b) hpred hroom
    refine ⟨p ++ m, ?_, ?_⟩
    · have hprod : (((l ++ [b]) ++ [a]).map f).prod =
          ((l ++ [b]).map f).prod * f a := by simp [mul_assoc]
      rw [hprod, toWord_mul, hp, he]
      simp [incoming, List.append_assoc]
    · have hmpos := List.length_pos_iff.mpr hm
      simp only [List.length_append, List.length_singleton]
      omega

/-- A reduced signed word cannot contract below its number of syllables. -/
theorem length_product_ge (l : List Letter) (hred : IsReduced l) :
    l.length ≤ length (l.map f).prod := by
  induction l using List.reverseRecOn with
  | nil => simp [length]
  | append_singleton l a ih =>
    obtain ⟨p, hp, hlen⟩ := product_tail f hne hpair htriple l a hred
    have hk : incoming f l a < length (f a) := by
      have hn : 0 < length (f a) := by
        exact Nat.pos_of_ne_zero (fun h => hne a ((length_eq_zero_iff (f a)).mp h))
      cases hl : l.getLast? with
      | none => simpa only [incoming, hl] using hn
      | some b =>
        have hba : Compatible b a :=
          (List.isChain_append.mp hred).2.2 b hl a (by simp)
        have hc := (hpair b a hba).2
        simp only [incoming, hl]
        omega
    simp only [length, hp, List.length_append, List.length_drop, List.length_singleton]
    change l.length + 1 ≤ p.length + (length (f a) - incoming f l a)
    omega

end Submission.NielsenWordLength
