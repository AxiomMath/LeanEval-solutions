module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupTurnScore
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Integral cyclic rotation from the four-letter turn statistic. -/
namespace Submission.FreeGroupCyclicRotation

open Submission.FreeGroupTurnScore
open FreeGroup

/-- Positions in the cyclic order `a,b,a⁻¹,b⁻¹`. -/
def position (a : Letter) : ℤ := (a.1 : ℤ) + if a.2 then 0 else 2

theorem turn_position_mod (a b : Letter) (h : a.1 = b.1 → a.2 = b.2) :
    (turn a b + position a - position b) % 4 = 0 := by
  rcases a with ⟨a, s⟩; rcases b with ⟨b, t⟩
  fin_cases a <;> fin_cases b <;> cases s <;> cases t <;>
    simp_all [turn, position]

theorem turnSum_position_mod (a : Letter) (l : List Letter)
    (h : IsReduced (a :: l)) :
    (turnSum (a :: l) + position a - position ((a :: l).getLast (by simp))) % 4 = 0 := by
  induction l generalizing a with
  | nil => simp [turnSum]
  | cons b l ih =>
    have hab : a.1 = b.1 → a.2 = b.2 := (List.isChain_cons_cons.mp h).1
    have ht : IsReduced (b :: l) := (List.isChain_cons_cons.mp h).2
    have hi := ih b ht
    have hp := turn_position_mod a b hab
    simp only [turnSum_cons_cons, List.getLast_cons_cons] at *
    omega

theorem cyclicTurnSum_mod (l : List Letter) (h : IsCyclicallyReduced l) :
    cyclicTurnSum l % 4 = 0 := by
  cases l with
  | nil => simp [cyclicTurnSum, closingTurn]
  | cons a l =>
    have hp := turnSum_position_mod a l h.1
    have hb : ((a :: l).getLast (by simp)).1 = a.1 →
        ((a :: l).getLast (by simp)).2 = a.2 := by
      apply h.2 _ _ a (by simp)
      exact List.getLast?_eq_getLast_of_ne_nil (by simp)
    have ht := turn_position_mod ((a :: l).getLast (by simp)) a hb
    simp only [cyclicTurnSum, closingTurn, List.getLast?_eq_getLast_of_ne_nil (by simp : a :: l ≠ []), List.head?_cons]
    omega

theorem reduceCyclically_eq (l : List Letter) (h : IsCyclicallyReduced l) :
    reduceCyclically l = l := by
  induction l using List.bidirectionalRec with
  | nil => simp
  | singleton a => simp
  | cons_append a l b ih =>
    rw [reduceCyclically.cons_append]
    have hb := (isCyclicallyReduced_cons_append_iff.mp h).2
    have hn : ¬ (b.1 = a.1 ∧ (!b.2) = a.2) := by
      rintro ⟨he, hi⟩
      have hh := hb he
      cases a.2 <;> cases b.2 <;> simp_all
    exact ite_eq_right hn

theorem reduceCyclically_conjugate (s c : List Letter) :
    reduceCyclically (s ++ c ++ invRev s) = reduceCyclically c := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [invRev_cons]
    change reduceCyclically (a :: (s ++ c ++ (invRev s ++ [(a.1, !a.2)]))) = _
    rw [← List.append_assoc, reduceCyclically.cons_append]
    simpa only [Bool.not_not, and_self, ite_true] using ih

@[simp] theorem turn_inverse_self (a : Letter) : turn a (invLetter a) = 0 := by
  simp [turn, invLetter]

@[simp] theorem invRev_head (l : List Letter) :
    (invRev l).head? = l.getLast?.map invLetter := by
  change (List.reverse (l.map invLetter)).head? = _
  simp only [List.head?_reverse, List.getLast?_map]

theorem turnSum_conjugate_close (s c : List Letter) :
    |turnSum (s ++ c ++ invRev s) - cyclicTurnSum c| ≤ 2 := by
  rw [turnSum_append, turnSum_append, turnSum_invRev]
  cases hs : s.getLast? with
  | none =>
    have he : s = [] := List.getLast?_eq_none_iff.mp hs
    subst s
    simp only [List.nil_append, invRev, List.map_nil, List.reverse_nil, turnSum_nil, zero_add]
    cases c with
    | nil => simp [cyclicTurnSum, closingTurn, bridgeTurn]
    | cons a c =>
      simp only [bridgeTurn, List.getLast?_nil, List.head?_nil, cyclicTurnSum,
        closingTurn, List.head?_cons]
      cases hc : (a :: c).getLast? with
      | none => simp
      | some b => simpa using (turn_abs_le b a).trans (by decide : (1 : ℤ) ≤ 2)
  | some a =>
    cases hc : c.head? with
    | none =>
      have he : c = [] := List.head?_eq_none_iff.mp hc
      subst c
      simp [bridgeTurn, hs, invRev_head, cyclicTurnSum, closingTurn]
    | some b =>
      have hcn : c ≠ [] := by intro he; simp [he] at hc
      have hcl := List.getLast?_eq_getLast_of_ne_nil hcn
      have hb := turn_cancel_bound (c.getLast hcn) (invLetter a) b
      have hii : invLetter (invLetter a) = a := by simp [invLetter]
      rw [hii] at hb
      simp only [bridgeTurn, hs, hc, List.getLast?_append_of_ne_nil s hcn,
        hcl, invRev_head, Option.map_some, cyclicTurnSum, closingTurn]
      have hh := abs_le.mp hb
      apply abs_le.mpr
      omega

/-- The integer rotation is the closed turn sum of the cyclic reduction. -/
def rotation (x : FreeGroup (Fin 2)) : ℤ :=
  cyclicTurnSum (reduceCyclically x.toWord) / 4

theorem four_mul_rotation (x : FreeGroup (Fin 2)) :
    4 * rotation x = cyclicTurnSum (reduceCyclically x.toWord) := by
  have hm := cyclicTurnSum_mod _ (reduceCyclically.isCyclicallyReduced x.isReduced_toWord)
  dsimp [rotation]
  omega


theorem openTurn_close (x : FreeGroup (Fin 2)) :
    |openTurn x - 4 * rotation x| ≤ 2 := by
  rw [four_mul_rotation]
  have h := turnSum_conjugate_close (reduceCyclically.conjugator x.toWord)
    (reduceCyclically x.toWord)
  rw [reduceCyclically.conj_conjugator_reduceCyclically] at h
  exact h

theorem cyclicTurnSum_replicate (l : List Letter) (n : ℕ) :
    cyclicTurnSum (List.replicate n l).flatten = (n : ℤ) * cyclicTurnSum l := by
  induction n with
  | zero => simp [cyclicTurnSum, closingTurn]
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases l with
      | nil => simp [cyclicTurnSum, closingTurn]
      | cons a l =>
        have hn : n + 1 ≠ 0 := by omega
        have hc : closingTurn (List.replicate (n + 1) (a :: l)).flatten =
            closingTurn (a :: l) := by
          simp [closingTurn, List.getLast?_flatten_replicate, List.head?_flatten_replicate]
        have hb : bridgeTurn (a :: l) (List.replicate (n + 1) (a :: l)).flatten =
            closingTurn (a :: l) := by
          simp [bridgeTurn, closingTurn, List.head?_flatten_replicate]
        have hf : closingTurn ((a :: l) ++ (List.replicate (n + 1) (a :: l)).flatten) =
            closingTurn (a :: l) := by
          have hn' : (List.replicate (n + 1) (a :: l)).flatten ≠ [] := by simp
          simp only [closingTurn, List.getLast?_append_of_ne_nil _ hn',
            List.head?_append, List.head?_cons]
          simp [List.getLast?_flatten_replicate]
        rw [List.replicate_succ, List.flatten_cons]
        dsimp only [cyclicTurnSum] at ih ⊢
        rw [turnSum_append, hb, hf]
        rw [hc] at ih
        change turnSum (a :: l) + turnSum (List.replicate (n + 1) (a :: l)).flatten +
          closingTurn (a :: l) + closingTurn (a :: l) = _
        simp only [Nat.cast_add, Nat.cast_one] at ih ⊢
        ring_nf at ih ⊢
        omega

theorem rotation_pow (x : FreeGroup (Fin 2)) (n : ℕ) :
    rotation (x ^ n) = (n : ℤ) * rotation x := by
  cases n with
  | zero => simp [rotation, cyclicTurnSum, closingTurn]
  | succ n =>
    have hr := reduceCyclically.isCyclicallyReduced x.isReduced_toWord
    have hs : reduceCyclically ((x ^ (n + 1)).toWord) =
        (List.replicate (n + 1) (reduceCyclically x.toWord)).flatten := by
      rw [FreeGroup.toWord_pow, reduceCyclically.reduce_flatten_replicate_succ x.isReduced_toWord,
        reduceCyclically_conjugate, reduceCyclically_eq _ (hr.flatten_replicate _)]
    have h1 := four_mul_rotation (x ^ (n + 1))
    rw [hs, cyclicTurnSum_replicate] at h1
    have h2 := four_mul_rotation x
    rw [← h2] at h1
    ring_nf at h1 ⊢
    omega

end Submission.FreeGroupCyclicRotation
