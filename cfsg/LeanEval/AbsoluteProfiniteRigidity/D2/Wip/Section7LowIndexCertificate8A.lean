module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 8A. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward8A (g : Generator) (i : Fin 8) : Fin 8 :=
  match g.val, i.val with
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => 0
  | 0, 3 => 4
  | 0, 4 => 5
  | 0, 5 => 3
  | 0, 6 => 6
  | 0, 7 => 7
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 6
  | 1, 3 => 4
  | 1, 4 => 3
  | 1, 5 => 7
  | 1, 6 => 2
  | 1, 7 => 5
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 7
  | 2, 3 => 5
  | 2, 4 => 6
  | 2, 5 => 3
  | 2, 6 => 4
  | 2, 7 => 2
  | _, _ => i

def backward8A (g : Generator) (i : Fin 8) : Fin 8 :=
  match g.val, i.val with
  | 0, 0 => 2
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 5
  | 0, 4 => 3
  | 0, 5 => 4
  | 0, 6 => 6
  | 0, 7 => 7
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 6
  | 1, 3 => 4
  | 1, 4 => 3
  | 1, 5 => 7
  | 1, 6 => 2
  | 1, 7 => 5
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 7
  | 2, 3 => 5
  | 2, 4 => 6
  | 2, 5 => 3
  | 2, 6 => 4
  | 2, 7 => 2
  | _, _ => i

def tablePermutation8A (g : Generator) : Equiv.Perm (Fin 8) where
  toFun := forward8A g
  invFun := backward8A g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation8A : Generator → Equiv.Perm (Fin 8) :=
  tablePermutation8A

private theorem permutation8A_eq_model :
    permutation8A = generatorPermutation model8A.x model8A.y model8A.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

def residual8A : Coordinate 8 → ZMod 2 := fun i ↦
  match coordinateIndex 8 i with
  | _ => 0

def extract8A : Matrix (Parameter 8) (Coordinate 8) (ZMod 2) := fun i j ↦
  match parameterIndex 8 i, coordinateIndex 8 j with
  | 0, 2 => 1
  | 0, 23 => 1
  | 1, 2 => 1
  | 1, 17 => 1
  | 1, 23 => 1
  | 2, 23 => 1
  | 3, 15 => 1
  | 3, 21 => 1
  | 4, 14 => 1
  | 4, 22 => 1
  | 4, 23 => 1
  | 5, 15 => 1
  | 6, 14 => 1
  | 6, 23 => 1
  | _, _ => 0

def correct8A : Matrix (Coordinate 8) (Fin 6 × Fin 8) (ZMod 2) := fun i j ↦
  match coordinateIndex 8 i, equationIndex 8 j with
  | 0, 0 => 1
  | 0, 7 => 1
  | 0, 18 => 1
  | 0, 32 => 1
  | 1, 7 => 1
  | 1, 18 => 1
  | 1, 32 => 1
  | 3, 3 => 1
  | 3, 7 => 1
  | 3, 11 => 1
  | 3, 13 => 1
  | 3, 18 => 1
  | 3, 20 => 1
  | 3, 27 => 1
  | 3, 42 => 1
  | 4, 7 => 1
  | 4, 11 => 1
  | 4, 13 => 1
  | 4, 18 => 1
  | 4, 20 => 1
  | 4, 27 => 1
  | 4, 35 => 1
  | 4, 42 => 1
  | 5, 35 => 1
  | 6, 6 => 1
  | 7, 7 => 1
  | 8, 6 => 1
  | 8, 7 => 1
  | 8, 8 => 1
  | 8, 10 => 1
  | 8, 18 => 1
  | 8, 24 => 1
  | 8, 32 => 1
  | 9, 6 => 1
  | 9, 7 => 1
  | 9, 10 => 1
  | 9, 18 => 1
  | 9, 24 => 1
  | 9, 32 => 1
  | 10, 10 => 1
  | 11, 18 => 1
  | 11, 20 => 1
  | 11, 42 => 1
  | 12, 11 => 1
  | 12, 18 => 1
  | 12, 20 => 1
  | 12, 42 => 1
  | 13, 13 => 1
  | 16, 16 => 1
  | 18, 18 => 1
  | 19, 19 => 1
  | 20, 20 => 1
  | _, _ => 0

private theorem model8A_row_0_0 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (0, 0) j = delta (0, 0) j := by
  revert j
  decide +kernel

private theorem model8A_row_0_1 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (0, 1) j = delta (0, 1) j := by
  revert j
  decide +kernel

private theorem model8A_row_0_2 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (0, 2) j = delta (0, 2) j := by
  revert j
  decide +kernel

private theorem model8A_row_0_3 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (0, 3) j = delta (0, 3) j := by
  revert j
  decide +kernel

private theorem model8A_row_0_4 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (0, 4) j = delta (0, 4) j := by
  revert j
  decide +kernel

private theorem model8A_row_0_5 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (0, 5) j = delta (0, 5) j := by
  revert j
  decide +kernel

private theorem model8A_row_0_6 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (0, 6) j = delta (0, 6) j := by
  revert j
  decide +kernel

private theorem model8A_row_0_7 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (0, 7) j = delta (0, 7) j := by
  revert j
  decide +kernel

private theorem model8A_row_1_0 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (1, 0) j = delta (1, 0) j := by
  revert j
  decide +kernel

private theorem model8A_row_1_1 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (1, 1) j = delta (1, 1) j := by
  revert j
  decide +kernel

private theorem model8A_row_1_2 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (1, 2) j = delta (1, 2) j := by
  revert j
  decide +kernel

private theorem model8A_row_1_3 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (1, 3) j = delta (1, 3) j := by
  revert j
  decide +kernel

private theorem model8A_row_1_4 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (1, 4) j = delta (1, 4) j := by
  revert j
  decide +kernel

private theorem model8A_row_1_5 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (1, 5) j = delta (1, 5) j := by
  revert j
  decide +kernel

private theorem model8A_row_1_6 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (1, 6) j = delta (1, 6) j := by
  revert j
  decide +kernel

private theorem model8A_row_1_7 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (1, 7) j = delta (1, 7) j := by
  revert j
  decide +kernel

private theorem model8A_row_2_0 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (2, 0) j = delta (2, 0) j := by
  revert j
  decide +kernel

private theorem model8A_row_2_1 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (2, 1) j = delta (2, 1) j := by
  revert j
  decide +kernel

private theorem model8A_row_2_2 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (2, 2) j = delta (2, 2) j := by
  revert j
  decide +kernel

private theorem model8A_row_2_3 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (2, 3) j = delta (2, 3) j := by
  revert j
  decide +kernel

private theorem model8A_row_2_4 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (2, 4) j = delta (2, 4) j := by
  revert j
  decide +kernel

private theorem model8A_row_2_5 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (2, 5) j = delta (2, 5) j := by
  revert j
  decide +kernel

private theorem model8A_row_2_6 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (2, 6) j = delta (2, 6) j := by
  revert j
  decide +kernel

private theorem model8A_row_2_7 (j : Coordinate 8) :
    certificateEntry 2 permutation8A residual8A extract8A correct8A
      (2, 7) j = delta (2, 7) j := by
  revert j
  decide +kernel

private theorem table8A_cocycleCertificate :
    HasCocycleCertificate 2 permutation8A residual8A := by
  refine ⟨extract8A, correct8A, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model8A_row_0_0 j
    · exact model8A_row_0_1 j
    · exact model8A_row_0_2 j
    · exact model8A_row_0_3 j
    · exact model8A_row_0_4 j
    · exact model8A_row_0_5 j
    · exact model8A_row_0_6 j
    · exact model8A_row_0_7 j
  · fin_cases i
    · exact model8A_row_1_0 j
    · exact model8A_row_1_1 j
    · exact model8A_row_1_2 j
    · exact model8A_row_1_3 j
    · exact model8A_row_1_4 j
    · exact model8A_row_1_5 j
    · exact model8A_row_1_6 j
    · exact model8A_row_1_7 j
  · fin_cases i
    · exact model8A_row_2_0 j
    · exact model8A_row_2_1 j
    · exact model8A_row_2_2 j
    · exact model8A_row_2_3 j
    · exact model8A_row_2_4 j
    · exact model8A_row_2_5 j
    · exact model8A_row_2_6 j
    · exact model8A_row_2_7 j

theorem model8A_cocycleCertificate :
    HasCocycleCertificate 2
      (generatorPermutation model8A.x model8A.y model8A.z) residual8A := by
  rw [← permutation8A_eq_model]
  exact table8A_cocycleCertificate

end

end Submission.Section7LowIndexCertificates

