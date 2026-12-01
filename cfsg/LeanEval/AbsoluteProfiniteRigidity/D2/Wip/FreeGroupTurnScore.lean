module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Tactic.FinCases
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Signed turns on the cyclically ordered letters `a,b,a⁻¹,b⁻¹`. -/

namespace Submission.FreeGroupTurnScore

abbrev Letter := Fin 2 × Bool

/-- The letter inverse, without reversing a word. -/
def invLetter (a : Letter) : Letter := (a.1, !a.2)

/-- One clockwise turn is positive. Equal and inverse letters score zero. -/
def turn (a b : Letter) : ℤ :=
  if a.1 = b.1 then 0
  else if a.2 = b.2 then (if a.1 = 0 then 1 else -1)
  else (if a.1 = 0 then -1 else 1)

/-- The open turn sum omits the last-to-first turn. -/
def turnSum : List Letter → ℤ
  | [] => 0
  | a :: l => (match l with | [] => 0 | b :: _ => turn a b) + turnSum l

/-- The last-to-first turn, taken to be zero on the empty word. -/
def closingTurn (l : List Letter) : ℤ :=
  match l.getLast?, l.head? with
  | some a, some b => turn a b
  | _, _ => 0

/-- Cyclic turn sum before any cyclic reduction. -/
def cyclicTurnSum (l : List Letter) : ℤ := turnSum l + closingTurn l

/-- The turn quasimorphism on the unique reduced word. -/
def openTurn (g : FreeGroup (Fin 2)) : ℤ := turnSum g.toWord

/-- The turn at a concatenation boundary. -/
def bridgeTurn (l₁ l₂ : List Letter) : ℤ :=
  match l₁.getLast?, l₂.head? with
  | some a, some b => turn a b
  | _, _ => 0

@[simp] theorem turn_self (a : Letter) : turn a a = 0 := by simp [turn]

@[simp] theorem turn_inv_inv (a b : Letter) :
    turn (invLetter a) (invLetter b) = turn a b := by
  rcases a with ⟨a, s⟩; rcases b with ⟨b, t⟩
  fin_cases a <;> fin_cases b <;> cases s <;> cases t <;> decide

theorem turn_swap (a b : Letter) : turn b a = -turn a b := by
  rcases a with ⟨a, s⟩; rcases b with ⟨b, t⟩
  fin_cases a <;> fin_cases b <;> cases s <;> cases t <;> decide

theorem turn_abs_le (a b : Letter) : |turn a b| ≤ 1 := by
  rcases a with ⟨a, s⟩; rcases b with ⟨b, t⟩
  fin_cases a <;> fin_cases b <;> cases s <;> cases t <;> decide

theorem turn_cancel_bound (a b c : Letter) :
    |turn a c - turn a b - turn (invLetter b) c| ≤ 2 := by
  rcases a with ⟨a, s⟩; rcases b with ⟨b, t⟩; rcases c with ⟨c, u⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    cases s <;> cases t <;> cases u <;> decide

@[simp] theorem turnSum_nil : turnSum [] = 0 := rfl
@[simp] theorem turnSum_singleton (a : Letter) : turnSum [a] = 0 := rfl
@[simp] theorem turnSum_cons_cons (a b : Letter) (l : List Letter) :
    turnSum (a :: b :: l) = turn a b + turnSum (b :: l) := rfl

theorem turnSum_append (l₁ l₂ : List Letter) :
    turnSum (l₁ ++ l₂) = turnSum l₁ + turnSum l₂ + bridgeTurn l₁ l₂ := by
  induction l₁ with
  | nil => simp [bridgeTurn]
  | cons a l ih =>
    cases l with
    | nil => cases l₂ <;> simp [turnSum, bridgeTurn, add_comm]
    | cons b l =>
      simp only [List.cons_append, turnSum_cons_cons] at ih ⊢
      rw [ih]
      simp [bridgeTurn]
      omega

theorem turnSum_invRev (l : List Letter) :
    turnSum (FreeGroup.invRev l) = -turnSum l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [FreeGroup.invRev_cons, turnSum_append, ih]
    cases l with
    | nil => simp [FreeGroup.invRev, bridgeTurn, turnSum]
    | cons b l =>
      simp only [FreeGroup.invRev, List.map_cons, List.reverse_cons,
        List.getLast?_concat, bridgeTurn,
        turnSum_cons_cons]
      change -turnSum (b :: l) + 0 + turn (invLetter b) (invLetter a) =
        -(turn a b + turnSum (b :: l))
      rw [turn_inv_inv, turn_swap a b]
      omega

@[simp] theorem openTurn_inv (g : FreeGroup (Fin 2)) :
    openTurn g⁻¹ = -openTurn g := by
  simp [openTurn, FreeGroup.toWord_inv, turnSum_invRev]

end Submission.FreeGroupTurnScore
