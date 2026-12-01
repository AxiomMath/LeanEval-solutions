module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 8B. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward8B (g : Generator) (i : Fin 8) : Fin 8 :=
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
  | 2, 3 => 6
  | 2, 4 => 5
  | 2, 5 => 4
  | 2, 6 => 3
  | 2, 7 => 2
  | _, _ => i

def backward8B (g : Generator) (i : Fin 8) : Fin 8 :=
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
  | 2, 3 => 6
  | 2, 4 => 5
  | 2, 5 => 4
  | 2, 6 => 3
  | 2, 7 => 2
  | _, _ => i

def tablePermutation8B (g : Generator) : Equiv.Perm (Fin 8) where
  toFun := forward8B g
  invFun := backward8B g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation8B : Generator → Equiv.Perm (Fin 8) :=
  tablePermutation8B

private theorem permutation8B_eq_model :
    permutation8B = generatorPermutation model8B.x model8B.y model8B.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

def residual8B : Coordinate 8 → ZMod 2 := fun i ↦
  match coordinateIndex 8 i with
  | _ => 0

def extract8B : Matrix (Parameter 8) (Coordinate 8) (ZMod 2) := fun i j ↦
  match parameterIndex 8 i, coordinateIndex 8 j with
  | 0, 2 => 1
  | 0, 23 => 1
  | 1, 2 => 1
  | 1, 17 => 1
  | 1, 23 => 1
  | 2, 23 => 1
  | 3, 14 => 1
  | 3, 22 => 1
  | 3, 23 => 1
  | 4, 15 => 1
  | 4, 21 => 1
  | 5, 15 => 1
  | 6, 14 => 1
  | 6, 23 => 1
  | _, _ => 0

def correct8B : Matrix (Coordinate 8) (Fin 6 × Fin 8) (ZMod 2) := fun i j ↦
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
  | 3, 13 => 1
  | 3, 18 => 1
  | 3, 19 => 1
  | 3, 27 => 1
  | 3, 42 => 1
  | 4, 3 => 1
  | 4, 6 => 1
  | 4, 19 => 1
  | 4, 35 => 1
  | 5, 3 => 1
  | 5, 6 => 1
  | 5, 7 => 1
  | 5, 13 => 1
  | 5, 18 => 1
  | 5, 27 => 1
  | 5, 35 => 1
  | 5, 42 => 1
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
  | 11, 11 => 1
  | 11, 18 => 1
  | 11, 19 => 1
  | 11, 42 => 1
  | 12, 18 => 1
  | 12, 19 => 1
  | 12, 42 => 1
  | 13, 13 => 1
  | 16, 16 => 1
  | 18, 18 => 1
  | 19, 19 => 1
  | 20, 20 => 1
  | _, _ => 0

private theorem model8B_row_0_0 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (0, 0) j = delta (0, 0) j := by
  revert j
  decide +kernel

private theorem model8B_row_0_1 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (0, 1) j = delta (0, 1) j := by
  revert j
  decide +kernel

private theorem model8B_row_0_2 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (0, 2) j = delta (0, 2) j := by
  revert j
  decide +kernel

private theorem model8B_row_0_3 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (0, 3) j = delta (0, 3) j := by
  revert j
  decide +kernel

private theorem model8B_row_0_4 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (0, 4) j = delta (0, 4) j := by
  revert j
  decide +kernel

private theorem model8B_row_0_5 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (0, 5) j = delta (0, 5) j := by
  revert j
  decide +kernel

private theorem model8B_row_0_6 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (0, 6) j = delta (0, 6) j := by
  revert j
  decide +kernel

private theorem model8B_row_0_7 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (0, 7) j = delta (0, 7) j := by
  revert j
  decide +kernel

private theorem model8B_row_1_0 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (1, 0) j = delta (1, 0) j := by
  revert j
  decide +kernel

private theorem model8B_row_1_1 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (1, 1) j = delta (1, 1) j := by
  revert j
  decide +kernel

private theorem model8B_row_1_2 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (1, 2) j = delta (1, 2) j := by
  revert j
  decide +kernel

private theorem model8B_row_1_3 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (1, 3) j = delta (1, 3) j := by
  revert j
  decide +kernel

private theorem model8B_row_1_4 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (1, 4) j = delta (1, 4) j := by
  revert j
  decide +kernel

private theorem model8B_row_1_5 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (1, 5) j = delta (1, 5) j := by
  revert j
  decide +kernel

private theorem model8B_row_1_6 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (1, 6) j = delta (1, 6) j := by
  revert j
  decide +kernel

private theorem model8B_row_1_7 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (1, 7) j = delta (1, 7) j := by
  revert j
  decide +kernel

private theorem model8B_row_2_0 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (2, 0) j = delta (2, 0) j := by
  revert j
  decide +kernel

private theorem model8B_row_2_1 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (2, 1) j = delta (2, 1) j := by
  revert j
  decide +kernel

private theorem model8B_row_2_2 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (2, 2) j = delta (2, 2) j := by
  revert j
  decide +kernel

private theorem model8B_row_2_3 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (2, 3) j = delta (2, 3) j := by
  revert j
  decide +kernel

private theorem model8B_row_2_4 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (2, 4) j = delta (2, 4) j := by
  revert j
  decide +kernel

private theorem model8B_row_2_5 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (2, 5) j = delta (2, 5) j := by
  revert j
  decide +kernel

private theorem model8B_row_2_6 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (2, 6) j = delta (2, 6) j := by
  revert j
  decide +kernel

private theorem model8B_row_2_7 (j : Coordinate 8) :
    certificateEntry 2 permutation8B residual8B extract8B correct8B
      (2, 7) j = delta (2, 7) j := by
  revert j
  decide +kernel

private theorem table8B_cocycleCertificate :
    HasCocycleCertificate 2 permutation8B residual8B := by
  refine ⟨extract8B, correct8B, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model8B_row_0_0 j
    · exact model8B_row_0_1 j
    · exact model8B_row_0_2 j
    · exact model8B_row_0_3 j
    · exact model8B_row_0_4 j
    · exact model8B_row_0_5 j
    · exact model8B_row_0_6 j
    · exact model8B_row_0_7 j
  · fin_cases i
    · exact model8B_row_1_0 j
    · exact model8B_row_1_1 j
    · exact model8B_row_1_2 j
    · exact model8B_row_1_3 j
    · exact model8B_row_1_4 j
    · exact model8B_row_1_5 j
    · exact model8B_row_1_6 j
    · exact model8B_row_1_7 j
  · fin_cases i
    · exact model8B_row_2_0 j
    · exact model8B_row_2_1 j
    · exact model8B_row_2_2 j
    · exact model8B_row_2_3 j
    · exact model8B_row_2_4 j
    · exact model8B_row_2_5 j
    · exact model8B_row_2_6 j
    · exact model8B_row_2_7 j

theorem model8B_cocycleCertificate :
    HasCocycleCertificate 2
      (generatorPermutation model8B.x model8B.y model8B.z) residual8B := by
  rw [← permutation8B_eq_model]
  exact table8B_cocycleCertificate

end

end Submission.Section7LowIndexCertificates

