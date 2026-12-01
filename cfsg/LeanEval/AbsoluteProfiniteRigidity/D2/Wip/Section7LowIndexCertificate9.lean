module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 9. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward9 (g : Generator) (i : Fin 9) : Fin 9 :=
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
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 2
  | 1, 3 => 3
  | 1, 4 => 6
  | 1, 5 => 7
  | 1, 6 => 4
  | 1, 7 => 5
  | 1, 8 => 8
  | 2, 0 => 0
  | 2, 1 => 4
  | 2, 2 => 5
  | 2, 3 => 3
  | 2, 4 => 1
  | 2, 5 => 2
  | 2, 6 => 6
  | 2, 7 => 7
  | 2, 8 => 8
  | _, _ => i

def backward9 (g : Generator) (i : Fin 9) : Fin 9 :=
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
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 2
  | 1, 3 => 3
  | 1, 4 => 6
  | 1, 5 => 7
  | 1, 6 => 4
  | 1, 7 => 5
  | 1, 8 => 8
  | 2, 0 => 0
  | 2, 1 => 4
  | 2, 2 => 5
  | 2, 3 => 3
  | 2, 4 => 1
  | 2, 5 => 2
  | 2, 6 => 6
  | 2, 7 => 7
  | 2, 8 => 8
  | _, _ => i

def tablePermutation9 (g : Generator) : Equiv.Perm (Fin 9) where
  toFun := forward9 g
  invFun := backward9 g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation9 : Generator → Equiv.Perm (Fin 9) :=
  tablePermutation9

private theorem permutation9_eq_model :
    permutation9 = generatorPermutation model9.x model9.y model9.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

def residual9 : Coordinate 9 → ZMod 3 := fun i ↦
  match coordinateIndex 9 i with
  | _ => 0

def extract9 : Matrix (Parameter 9) (Coordinate 9) (ZMod 3) := fun i j ↦
  match parameterIndex 9 i, coordinateIndex 9 j with
  | 0, 2 => 1
  | 0, 7 => 2
  | 0, 16 => 1
  | 0, 23 => 1
  | 1, 8 => 1
  | 1, 15 => 1
  | 1, 22 => 1
  | 2, 7 => 2
  | 2, 16 => 1
  | 2, 23 => 1
  | 3, 5 => 1
  | 3, 7 => 2
  | 3, 16 => 1
  | 4, 8 => 1
  | 4, 15 => 1
  | 5, 7 => 2
  | 5, 16 => 1
  | 6, 8 => 1
  | 7, 7 => 2
  | _, _ => 0

def correct9 : Matrix (Coordinate 9) (Fin 6 × Fin 9) (ZMod 3) := fun i j ↦
  match coordinateIndex 9 i, equationIndex 9 j with
  | 0, 3 => 2
  | 0, 6 => 2
  | 0, 12 => 2
  | 0, 14 => 1
  | 0, 18 => 2
  | 0, 20 => 1
  | 0, 30 => 2
  | 0, 36 => 2
  | 1, 0 => 1
  | 1, 3 => 1
  | 1, 6 => 1
  | 1, 12 => 1
  | 1, 14 => 2
  | 1, 18 => 1
  | 1, 20 => 2
  | 1, 30 => 1
  | 1, 36 => 1
  | 3, 6 => 2
  | 3, 12 => 2
  | 3, 14 => 1
  | 3, 30 => 2
  | 4, 3 => 1
  | 4, 6 => 1
  | 4, 12 => 1
  | 4, 14 => 2
  | 4, 30 => 1
  | 6, 6 => 1
  | 9, 9 => 2
  | 10, 10 => 2
  | 11, 11 => 2
  | 12, 12 => 2
  | 13, 13 => 1
  | 14, 14 => 1
  | 17, 17 => 2
  | 18, 18 => 2
  | 19, 19 => 1
  | 20, 20 => 1
  | 21, 21 => 2
  | 24, 24 => 2
  | 25, 25 => 2
  | 26, 26 => 2
  | _, _ => 0

private theorem model9_row_0_0 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (0, 0) j = delta (0, 0) j := by
  revert j
  decide +kernel

private theorem model9_row_0_1 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (0, 1) j = delta (0, 1) j := by
  revert j
  decide +kernel

private theorem model9_row_0_2 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (0, 2) j = delta (0, 2) j := by
  revert j
  decide +kernel

private theorem model9_row_0_3 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (0, 3) j = delta (0, 3) j := by
  revert j
  decide +kernel

private theorem model9_row_0_4 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (0, 4) j = delta (0, 4) j := by
  revert j
  decide +kernel

private theorem model9_row_0_5 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (0, 5) j = delta (0, 5) j := by
  revert j
  decide +kernel

private theorem model9_row_0_6 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (0, 6) j = delta (0, 6) j := by
  revert j
  decide +kernel

private theorem model9_row_0_7 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (0, 7) j = delta (0, 7) j := by
  revert j
  decide +kernel

private theorem model9_row_0_8 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (0, 8) j = delta (0, 8) j := by
  revert j
  decide +kernel

private theorem model9_row_1_0 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (1, 0) j = delta (1, 0) j := by
  revert j
  decide +kernel

private theorem model9_row_1_1 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (1, 1) j = delta (1, 1) j := by
  revert j
  decide +kernel

private theorem model9_row_1_2 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (1, 2) j = delta (1, 2) j := by
  revert j
  decide +kernel

private theorem model9_row_1_3 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (1, 3) j = delta (1, 3) j := by
  revert j
  decide +kernel

private theorem model9_row_1_4 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (1, 4) j = delta (1, 4) j := by
  revert j
  decide +kernel

private theorem model9_row_1_5 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (1, 5) j = delta (1, 5) j := by
  revert j
  decide +kernel

private theorem model9_row_1_6 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (1, 6) j = delta (1, 6) j := by
  revert j
  decide +kernel

private theorem model9_row_1_7 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (1, 7) j = delta (1, 7) j := by
  revert j
  decide +kernel

private theorem model9_row_1_8 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (1, 8) j = delta (1, 8) j := by
  revert j
  decide +kernel

private theorem model9_row_2_0 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (2, 0) j = delta (2, 0) j := by
  revert j
  decide +kernel

private theorem model9_row_2_1 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (2, 1) j = delta (2, 1) j := by
  revert j
  decide +kernel

private theorem model9_row_2_2 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (2, 2) j = delta (2, 2) j := by
  revert j
  decide +kernel

private theorem model9_row_2_3 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (2, 3) j = delta (2, 3) j := by
  revert j
  decide +kernel

private theorem model9_row_2_4 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (2, 4) j = delta (2, 4) j := by
  revert j
  decide +kernel

private theorem model9_row_2_5 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (2, 5) j = delta (2, 5) j := by
  revert j
  decide +kernel

private theorem model9_row_2_6 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (2, 6) j = delta (2, 6) j := by
  revert j
  decide +kernel

private theorem model9_row_2_7 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (2, 7) j = delta (2, 7) j := by
  revert j
  decide +kernel

private theorem model9_row_2_8 (j : Coordinate 9) :
    certificateEntry 3 permutation9 residual9 extract9 correct9
      (2, 8) j = delta (2, 8) j := by
  revert j
  decide +kernel

private theorem table9_cocycleCertificate :
    HasCocycleCertificate 3 permutation9 residual9 := by
  refine ⟨extract9, correct9, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model9_row_0_0 j
    · exact model9_row_0_1 j
    · exact model9_row_0_2 j
    · exact model9_row_0_3 j
    · exact model9_row_0_4 j
    · exact model9_row_0_5 j
    · exact model9_row_0_6 j
    · exact model9_row_0_7 j
    · exact model9_row_0_8 j
  · fin_cases i
    · exact model9_row_1_0 j
    · exact model9_row_1_1 j
    · exact model9_row_1_2 j
    · exact model9_row_1_3 j
    · exact model9_row_1_4 j
    · exact model9_row_1_5 j
    · exact model9_row_1_6 j
    · exact model9_row_1_7 j
    · exact model9_row_1_8 j
  · fin_cases i
    · exact model9_row_2_0 j
    · exact model9_row_2_1 j
    · exact model9_row_2_2 j
    · exact model9_row_2_3 j
    · exact model9_row_2_4 j
    · exact model9_row_2_5 j
    · exact model9_row_2_6 j
    · exact model9_row_2_7 j
    · exact model9_row_2_8 j

theorem model9_cocycleCertificate :
    HasCocycleCertificate 3
      (generatorPermutation model9.x model9.y model9.z) residual9 := by
  rw [← permutation9_eq_model]
  exact table9_cocycleCertificate

end

end Submission.Section7LowIndexCertificates

