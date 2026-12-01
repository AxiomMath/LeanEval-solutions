module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7Presentation

@[expose] public section

/-!
# Explicit low-index permutation models

This file records the transitive permutation triples which occur in degrees
six through twelve for the six-relator presentation.  The classification of
arbitrary actions is kept separate; the declarations here are the small,
fully computational targets used by that classification and by the ensuing
Schreier linear algebra.
-/

namespace Submission.Section7LowIndexModels

open AbsoluteProfiniteRigidity.Section7Presentation

noncomputable section

/-- A named triple of permutations. -/
structure PermTriple (n : ℕ) where
  x : Equiv.Perm (Fin n)
  y : Equiv.Perm (Fin n)
  z : Equiv.Perm (Fin n)

def cycleThree {n : ℕ} (a b c : Fin n) :
    Equiv.Perm (Fin n) :=
  Equiv.swap a b * Equiv.swap b c

def swapProduct {n : ℕ} (s : List (Fin n × Fin n)) :
    Equiv.Perm (Fin n) :=
  (s.map fun p ↦ Equiv.swap p.1 p.2).prod

def cyclesTwo : Equiv.Perm (Fin 6) :=
  cycleThree 0 1 2 * cycleThree 3 4 5

def cyclesTwoSeven : Equiv.Perm (Fin 7) :=
  cycleThree 0 1 2 * cycleThree 3 4 5

def cyclesTwoEight : Equiv.Perm (Fin 8) :=
  cycleThree 0 1 2 * cycleThree 3 4 5

def cyclesThreeNine : Equiv.Perm (Fin 9) :=
  cycleThree 0 1 2 * cycleThree 3 4 5 * cycleThree 6 7 8

def cyclesThreeTen : Equiv.Perm (Fin 10) :=
  cycleThree 0 1 2 * cycleThree 3 4 5 * cycleThree 6 7 8

def cyclesThreeTwelve : Equiv.Perm (Fin 12) :=
  { toFun := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 9, 10, 11]
    invFun := ![2, 0, 1, 5, 3, 4, 8, 6, 7, 9, 10, 11]
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def cyclesFourTwelve : Equiv.Perm (Fin 12) :=
  { toFun := ![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9]
    invFun := ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10]
    left_inv := by intro i; fin_cases i <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

/-- The two degree-six models. -/
def model6A : PermTriple 6 :=
  ⟨cyclesTwo,
    swapProduct [(1, 3), (2, 4)],
    swapProduct [(1, 3), (2, 4)]⟩

def model6B : PermTriple 6 :=
  ⟨cyclesTwo,
    swapProduct [(1, 3), (2, 4)],
    swapProduct [(0, 3), (2, 5)]⟩

/-- The four degree-seven models. -/
def model7A : PermTriple 7 :=
  ⟨cyclesTwoSeven,
    swapProduct [(3, 4), (5, 6)],
    swapProduct [(1, 4), (2, 5)]⟩

def model7B : PermTriple 7 :=
  ⟨cyclesTwoSeven,
    swapProduct [(3, 4), (5, 6)],
    swapProduct [(1, 5), (2, 3)]⟩

def model7C : PermTriple 7 :=
  ⟨cyclesTwoSeven,
    swapProduct [(1, 3), (2, 4)],
    swapProduct [(3, 5), (4, 6)]⟩

def model7D : PermTriple 7 :=
  ⟨cyclesTwoSeven,
    swapProduct [(1, 3), (2, 4)],
    swapProduct [(3, 6), (4, 5)]⟩

/-- The two degree-eight models. -/
def model8A : PermTriple 8 :=
  ⟨cyclesTwoEight,
    swapProduct [(0, 1), (2, 6), (3, 4), (5, 7)],
    swapProduct [(0, 1), (2, 7), (3, 5), (4, 6)]⟩

def model8B : PermTriple 8 :=
  ⟨cyclesTwoEight,
    swapProduct [(0, 1), (2, 6), (3, 4), (5, 7)],
    swapProduct [(0, 1), (2, 7), (3, 6), (4, 5)]⟩

/-- The unique degree-nine and degree-ten models. -/
def model9 : PermTriple 9 :=
  ⟨cyclesThreeNine,
    swapProduct [(4, 6), (5, 7)],
    swapProduct [(1, 4), (2, 5)]⟩

def model10 : PermTriple 10 :=
  ⟨cyclesThreeTen,
    swapProduct [(1, 3), (2, 4), (6, 7), (8, 9)],
    swapProduct [(1, 6), (2, 7), (3, 4), (5, 9)]⟩

/-- The seven degree-twelve models.  The first has three three-cycles in
the normalized order-three generator; the other six have four. -/
def model12A : PermTriple 12 :=
  ⟨cyclesThreeTwelve,
    swapProduct [(0, 1), (2, 9), (3, 4), (5, 10), (6, 7), (8, 11)],
    swapProduct [(0, 1), (2, 10), (3, 4), (5, 11), (6, 7), (8, 9)]⟩

def model12B : PermTriple 12 :=
  ⟨cyclesFourTwelve,
    swapProduct [(1, 3), (2, 4), (7, 9), (8, 10)],
    swapProduct [(0, 7), (2, 6), (3, 11), (5, 10)]⟩

def model12CommonY : Equiv.Perm (Fin 12) :=
  swapProduct [(0, 3), (1, 6), (2, 9), (4, 11), (5, 7), (8, 10)]

def model12C : PermTriple 12 :=
  ⟨cyclesFourTwelve, model12CommonY, model12CommonY⟩

def model12D : PermTriple 12 :=
  ⟨cyclesFourTwelve, model12CommonY,
    swapProduct [(0, 3), (1, 6), (2, 10), (4, 9), (5, 7), (8, 11)]⟩

def model12E : PermTriple 12 :=
  ⟨cyclesFourTwelve, model12CommonY,
    swapProduct [(0, 3), (1, 6), (2, 11), (4, 10), (5, 7), (8, 9)]⟩

def model12F : PermTriple 12 :=
  ⟨cyclesFourTwelve, model12CommonY,
    swapProduct [(0, 4), (1, 9), (2, 7), (3, 10), (5, 6), (8, 11)]⟩

def model12G : PermTriple 12 :=
  ⟨cyclesFourTwelve, model12CommonY,
    swapProduct [(0, 7), (1, 10), (2, 5), (3, 9), (4, 8), (6, 11)]⟩

end

end Submission.Section7LowIndexModels
