module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupCancellationLength

@[expose] public section

/-! A new syllable cancels only inside the retained tail of its predecessor
when the two neighboring overlap lengths do not cover that predecessor. -/
namespace Submission.FreeGroupRetainedTail

open FreeGroup
open Submission.FreeGroupCancellationLength

variable {α : Type*} [DecidableEq α]

theorem extend_retained_tail
    (x y : FreeGroup α) (front : List (α × Bool)) (incoming : ℕ)
    (hprefix : IsReduced (front ++ x.toWord.drop incoming))
    (hroom : incoming + cancellation x y < length x) :
    ∃ middle : List (α × Bool), middle ≠ [] ∧
      IsReduced (front ++ middle ++ y.toWord.drop (cancellation x y)) ∧
      reduce ((front ++ x.toWord.drop incoming) ++ y.toWord) =
        front ++ middle ++ y.toWord.drop (cancellation x y) ∧
      middle.length + incoming + cancellation x y = length x := by
  obtain ⟨p, s, q, hx, hy, hp, hr, hc⟩ := cancellation_decomposition x y
  have hin : incoming < p.length := by
    simp only [length, hx, List.length_append, hc] at hroom
    omega
  have hdrop : x.toWord.drop incoming = p.drop incoming ++ s := by
    rw [hx, List.drop_append_of_le_length hin.le]
  have htail : y.toWord.drop (cancellation x y) = q := by
    rw [hc, hy]
    have hl : (invRev s).length = s.length := by simp [invRev]
    rw [← hl, List.drop_left]
  have hnonempty : p.drop incoming ≠ [] := by
    intro hn
    have hlen := congrArg List.length hn
    simp only [List.length_drop, List.length_nil] at hlen
    omega
  have hleft : IsReduced (front ++ p.drop incoming) := by
    rw [hdrop] at hprefix
    exact hprefix.infix ⟨[], s, by simp [List.append_assoc]⟩
  have hright : IsReduced (p.drop incoming ++ q) := by
    apply hr.infix
    refine ⟨p.take incoming, [], ?_⟩
    simp only [List.append_nil, ← List.append_assoc, List.take_append_drop]
  have hfinal : IsReduced (front ++ p.drop incoming ++ q) :=
    IsReduced.append_overlap hleft hright hnonempty
  refine ⟨p.drop incoming, hnonempty, ?_, ?_, ?_⟩
  · simpa only [htail] using hfinal
  · rw [hdrop, htail, hy, ← hfinal.reduce_eq]
    apply reduce.sound
    simp only [← mul_mk, ← inv_mk]
    group
  · simp only [List.length_drop, hc, length, hx, List.length_append]
    omega

end Submission.FreeGroupRetainedTail
