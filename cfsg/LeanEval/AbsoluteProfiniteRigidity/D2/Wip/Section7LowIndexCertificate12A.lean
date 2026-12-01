module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 12A. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward12A (g : Generator) (i : Fin 12) : Fin 12 :=
  match g.val, i.val with
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => 0
  | 0, 3 => 4
  | 0, 4 => 5
  | 0, 5 => 3
  | 0, 6 => 7
  | 0, 7 => 8
  | 0, 8 => 6
  | 0, 9 => 9
  | 0, 10 => 10
  | 0, 11 => 11
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 9
  | 1, 3 => 4
  | 1, 4 => 3
  | 1, 5 => 10
  | 1, 6 => 7
  | 1, 7 => 6
  | 1, 8 => 11
  | 1, 9 => 2
  | 1, 10 => 5
  | 1, 11 => 8
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 10
  | 2, 3 => 4
  | 2, 4 => 3
  | 2, 5 => 11
  | 2, 6 => 7
  | 2, 7 => 6
  | 2, 8 => 9
  | 2, 9 => 8
  | 2, 10 => 2
  | 2, 11 => 5
  | _, _ => i

def backward12A (g : Generator) (i : Fin 12) : Fin 12 :=
  match g.val, i.val with
  | 0, 0 => 2
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 5
  | 0, 4 => 3
  | 0, 5 => 4
  | 0, 6 => 8
  | 0, 7 => 6
  | 0, 8 => 7
  | 0, 9 => 9
  | 0, 10 => 10
  | 0, 11 => 11
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 9
  | 1, 3 => 4
  | 1, 4 => 3
  | 1, 5 => 10
  | 1, 6 => 7
  | 1, 7 => 6
  | 1, 8 => 11
  | 1, 9 => 2
  | 1, 10 => 5
  | 1, 11 => 8
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 10
  | 2, 3 => 4
  | 2, 4 => 3
  | 2, 5 => 11
  | 2, 6 => 7
  | 2, 7 => 6
  | 2, 8 => 9
  | 2, 9 => 8
  | 2, 10 => 2
  | 2, 11 => 5
  | _, _ => i

def tablePermutation12A (g : Generator) : Equiv.Perm (Fin 12) where
  toFun := forward12A g
  invFun := backward12A g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation12A : Generator → Equiv.Perm (Fin 12) :=
  tablePermutation12A

theorem permutation12A_eq_model :
    permutation12A = generatorPermutation model12A.x model12A.y model12A.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

def residual12A : Coordinate 12 → ZMod 7 := fun i ↦
  match coordinateIndex 12 i with
  | _ => 0

def extract12A : Matrix (Parameter 12) (Coordinate 12) (ZMod 7) := fun i j ↦
  match parameterIndex 12 i, coordinateIndex 12 j with
  | 0, 2 => 1
  | 0, 22 => 6
  | 0, 34 => 1
  | 0, 35 => 1
  | 1, 2 => 1
  | 1, 22 => 6
  | 1, 25 => 6
  | 1, 34 => 1
  | 1, 35 => 1
  | 2, 22 => 6
  | 2, 34 => 1
  | 2, 35 => 1
  | 3, 5 => 1
  | 3, 35 => 1
  | 4, 5 => 1
  | 4, 28 => 6
  | 4, 35 => 1
  | 5, 35 => 1
  | 6, 8 => 1
  | 6, 23 => 1
  | 7, 8 => 1
  | 7, 23 => 1
  | 7, 31 => 6
  | 8, 23 => 1
  | 9, 23 => 1
  | 9, 33 => 6
  | 10, 22 => 6
  | 10, 35 => 1
  | _, _ => 0

def correct12A : Matrix (Coordinate 12) (Fin 6 × Fin 12) (ZMod 7) := fun i j ↦
  match coordinateIndex 12 i, equationIndex 12 j with
  | 0, 0 => 1
  | 0, 10 => 5
  | 0, 26 => 6
  | 0, 48 => 1
  | 1, 10 => 2
  | 1, 26 => 1
  | 1, 48 => 6
  | 3, 3 => 1
  | 3, 11 => 5
  | 3, 29 => 6
  | 3, 51 => 1
  | 4, 11 => 2
  | 4, 29 => 1
  | 4, 51 => 6
  | 6, 6 => 1
  | 6, 9 => 5
  | 6, 32 => 6
  | 6, 54 => 1
  | 7, 9 => 2
  | 7, 32 => 1
  | 7, 54 => 6
  | 9, 9 => 5
  | 10, 10 => 5
  | 11, 11 => 5
  | 12, 9 => 2
  | 12, 10 => 5
  | 12, 12 => 1
  | 12, 14 => 1
  | 12, 26 => 6
  | 12, 36 => 6
  | 12, 48 => 1
  | 13, 9 => 5
  | 13, 10 => 2
  | 13, 14 => 6
  | 13, 26 => 1
  | 13, 36 => 1
  | 13, 48 => 6
  | 14, 14 => 1
  | 14, 26 => 1
  | 14, 29 => 1
  | 14, 32 => 1
  | 14, 62 => 6
  | 15, 10 => 2
  | 15, 11 => 5
  | 15, 15 => 1
  | 15, 17 => 1
  | 15, 29 => 6
  | 15, 39 => 6
  | 15, 51 => 1
  | 16, 10 => 5
  | 16, 11 => 2
  | 16, 17 => 6
  | 16, 29 => 1
  | 16, 39 => 1
  | 16, 51 => 6
  | 17, 17 => 1
  | 18, 9 => 5
  | 18, 11 => 2
  | 18, 18 => 1
  | 18, 20 => 1
  | 18, 32 => 6
  | 18, 42 => 6
  | 18, 54 => 1
  | 19, 9 => 2
  | 19, 11 => 5
  | 19, 20 => 6
  | 19, 32 => 1
  | 19, 42 => 1
  | 19, 54 => 6
  | 20, 20 => 1
  | 21, 26 => 6
  | 21, 29 => 6
  | 21, 32 => 6
  | 21, 62 => 1
  | 24, 24 => 1
  | 26, 26 => 1
  | 27, 27 => 1
  | 29, 29 => 1
  | 30, 30 => 1
  | 32, 32 => 1
  | _, _ => 0

end

end Submission.Section7LowIndexCertificates
