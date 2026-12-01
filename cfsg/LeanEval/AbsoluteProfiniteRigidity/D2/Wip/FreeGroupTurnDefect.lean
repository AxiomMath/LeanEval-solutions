module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupTurnScore
public import Mathlib.Data.List.Induction
public import Mathlib.Tactic.Group

@[expose] public section

namespace Submission.FreeGroupTurnScore

open FreeGroup

/-- Products of reduced words cancel a single inverse overlap. -/
theorem exists_cancellation_decomposition {α : Type*}
    (u v : List (α × Bool)) (hu : IsReduced u) (hv : IsReduced v) :
    ∃ x s y, u = x ++ s ∧ v = invRev s ++ y ∧ IsReduced (x ++ y) := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact ⟨[], [], v, rfl, rfl, hv⟩
  | append_singleton u a ih =>
    cases v with
    | nil => exact ⟨u ++ [a], [], [], by simp, rfl, by simpa using hu⟩
    | cons b v =>
      by_cases hab : a.1 = b.1 ∧ a.2 = !b.2
      · have hu' : IsReduced u := hu.infix ⟨[], [a], by simp⟩
        have hv' : IsReduced v := hv.infix ⟨[b], [], by simp⟩
        obtain ⟨x, s, y, hxu, hyv, hxy⟩ := ih v hu' hv'
        refine ⟨x, s ++ [a], y, ?_, ?_, hxy⟩
        · simp [hxu, List.append_assoc]
        · have hab' : b = (a.1, !a.2) :=
            Prod.ext hab.1.symm (by simpa using congrArg Bool.not hab.2.symm)
          rw [FreeGroup.invRev_append]
          change b :: v = (a.1, !a.2) :: (invRev s ++ y)
          rw [← hab', ← hyv]
      · refine ⟨u ++ [a], [], b :: v, by simp, rfl, ?_⟩
        apply List.IsChain.append hu hv
        intro c hc d hd
        have hc' : c = a := by simpa using hc.symm
        have hd' : d = b := by simpa using hd.symm
        subst c; subst d
        simpa using hab

/-- The concatenation after maximal cancellation is the canonical reduced product. -/
theorem reduce_product_of_cancellation
    {u v x s y : List Letter}
    (hu : u = x ++ s) (hv : v = invRev s ++ y)
    (hxy : IsReduced (x ++ y)) : reduce (u ++ v) = x ++ y := by
  rw [← hxy.reduce_eq]
  apply reduce.sound
  rw [hu, hv]
  simp only [← mul_mk, ← inv_mk]
  group

theorem bridgeTurn_abs_le (x y : List Letter) : |bridgeTurn x y| ≤ 1 := by
  unfold bridgeTurn
  cases hx : x.getLast? <;> cases hy : y.head? <;> simp only
  · decide
  · decide
  · decide
  · exact turn_abs_le _ _

/-- All turns in the inverse overlap cancel, leaving only three boundary turns. -/
theorem turnSum_cancellation_bound (x s y : List Letter) :
    |turnSum (x ++ y) - turnSum (x ++ s) - turnSum (invRev s ++ y)| ≤ 2 := by
  rw [turnSum_append, turnSum_append, turnSum_append, turnSum_invRev]
  have hid : turnSum x + turnSum y + bridgeTurn x y -
      (turnSum x + turnSum s + bridgeTurn x s) -
      (-turnSum s + turnSum y + bridgeTurn (invRev s) y) =
      bridgeTurn x y - bridgeTurn x s - bridgeTurn (invRev s) y := by omega
  rw [hid]
  cases s with
  | nil =>
    simpa [bridgeTurn] using (bridgeTurn_abs_le x y).trans (show (1:ℤ) ≤ 2 by decide)
  | cons b s =>
    cases hx : x.getLast? with
    | none =>
      cases y with
      | nil => simp [bridgeTurn, hx]
      | cons c y =>
        simpa [bridgeTurn, hx, FreeGroup.invRev, invLetter] using
          (turn_abs_le (invLetter b) c).trans (show (1:ℤ) ≤ 2 by decide)
    | some a =>
      cases y with
      | nil =>
        simpa [bridgeTurn, hx] using
          (turn_abs_le a b).trans (show (1:ℤ) ≤ 2 by decide)
      | cons c y =>
        simpa [bridgeTurn, hx, FreeGroup.invRev, invLetter] using turn_cancel_bound a b c

/-- The open turn score has defect at most two before dividing by four. -/
theorem openTurn_mul_defect (g h : FreeGroup (Fin 2)) :
    |openTurn (g * h) - openTurn g - openTurn h| ≤ 2 := by
  obtain ⟨x, s, y, hg, hh, hxy⟩ := exists_cancellation_decomposition
    g.toWord h.toWord (FreeGroup.isReduced_toWord (x := g)) (FreeGroup.isReduced_toWord (x := h))
  have heq := reduce_product_of_cancellation hg hh hxy
  unfold openTurn
  rw [FreeGroup.toWord_mul, heq, hg, hh]
  exact turnSum_cancellation_bound x s y

end Submission.FreeGroupTurnScore
