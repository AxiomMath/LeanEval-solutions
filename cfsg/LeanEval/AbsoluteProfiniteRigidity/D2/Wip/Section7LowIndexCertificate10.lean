module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 10. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward10 (g : Generator) (i : Fin 10) : Fin 10 :=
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
  | 1, 0 => 0
  | 1, 1 => 3
  | 1, 2 => 4
  | 1, 3 => 1
  | 1, 4 => 2
  | 1, 5 => 5
  | 1, 6 => 7
  | 1, 7 => 6
  | 1, 8 => 9
  | 1, 9 => 8
  | 2, 0 => 0
  | 2, 1 => 6
  | 2, 2 => 7
  | 2, 3 => 4
  | 2, 4 => 3
  | 2, 5 => 9
  | 2, 6 => 1
  | 2, 7 => 2
  | 2, 8 => 8
  | 2, 9 => 5
  | _, _ => i

def backward10 (g : Generator) (i : Fin 10) : Fin 10 :=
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
  | 1, 0 => 0
  | 1, 1 => 3
  | 1, 2 => 4
  | 1, 3 => 1
  | 1, 4 => 2
  | 1, 5 => 5
  | 1, 6 => 7
  | 1, 7 => 6
  | 1, 8 => 9
  | 1, 9 => 8
  | 2, 0 => 0
  | 2, 1 => 6
  | 2, 2 => 7
  | 2, 3 => 4
  | 2, 4 => 3
  | 2, 5 => 9
  | 2, 6 => 1
  | 2, 7 => 2
  | 2, 8 => 8
  | 2, 9 => 5
  | _, _ => i

def tablePermutation10 (g : Generator) : Equiv.Perm (Fin 10) where
  toFun := forward10 g
  invFun := backward10 g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation10 : Generator → Equiv.Perm (Fin 10) :=
  tablePermutation10

private theorem permutation10_eq_model :
    permutation10 = generatorPermutation model10.x model10.y model10.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

def residual10 : Coordinate 10 → ZMod 5 := fun i ↦
  match coordinateIndex 10 i with
  | 4 => 4
  | 5 => 1
  | _ => 0

def extract10 : Matrix (Parameter 10) (Coordinate 10) (ZMod 5) := fun i j ↦
  match parameterIndex 10 i, coordinateIndex 10 j with
  | 0, 2 => 1
  | 0, 8 => 1
  | 0, 17 => 4
  | 0, 19 => 1
  | 0, 27 => 1
  | 1, 8 => 1
  | 1, 19 => 1
  | 1, 26 => 1
  | 2, 8 => 1
  | 2, 17 => 4
  | 2, 19 => 1
  | 2, 27 => 1
  | 3, 8 => 1
  | 3, 14 => 4
  | 3, 17 => 4
  | 3, 19 => 1
  | 3, 24 => 1
  | 3, 27 => 1
  | 4, 8 => 1
  | 4, 14 => 4
  | 4, 17 => 4
  | 4, 19 => 1
  | 4, 27 => 1
  | 5, 29 => 1
  | 6, 8 => 1
  | 6, 19 => 1
  | 7, 8 => 1
  | 7, 17 => 4
  | 7, 19 => 1
  | 8, 19 => 1
  | 10, 5 => 1
  | 10, 8 => 4
  | 10, 14 => 1
  | 10, 17 => 1
  | 10, 19 => 4
  | 10, 24 => 4
  | 10, 27 => 4
  | 10, 29 => 1
  | _, _ => 0

def correct10 : Matrix (Coordinate 10) (Fin 6 × Fin 10) (ZMod 5) := fun i j ↦
  match coordinateIndex 10 i, equationIndex 10 j with
  | 0, 6 => 4
  | 0, 9 => 3
  | 0, 18 => 1
  | 0, 20 => 3
  | 0, 22 => 1
  | 0, 36 => 4
  | 0, 40 => 4
  | 1, 0 => 1
  | 1, 6 => 1
  | 1, 9 => 2
  | 1, 18 => 4
  | 1, 20 => 2
  | 1, 22 => 4
  | 1, 36 => 1
  | 1, 40 => 1
  | 3, 3 => 1
  | 3, 9 => 2
  | 3, 25 => 4
  | 3, 43 => 1
  | 4, 9 => 3
  | 4, 25 => 1
  | 4, 43 => 4
  | 6, 6 => 1
  | 6, 9 => 2
  | 6, 18 => 4
  | 6, 36 => 1
  | 7, 9 => 3
  | 7, 18 => 1
  | 7, 36 => 4
  | 9, 9 => 2
  | 10, 10 => 3
  | 11, 3 => 4
  | 11, 6 => 1
  | 11, 10 => 3
  | 11, 11 => 1
  | 11, 12 => 1
  | 11, 18 => 4
  | 11, 20 => 2
  | 11, 22 => 4
  | 11, 25 => 1
  | 11, 30 => 4
  | 11, 36 => 1
  | 11, 40 => 1
  | 11, 43 => 4
  | 12, 12 => 1
  | 13, 3 => 1
  | 13, 6 => 4
  | 13, 10 => 2
  | 13, 12 => 4
  | 13, 18 => 1
  | 13, 20 => 3
  | 13, 22 => 1
  | 13, 25 => 4
  | 13, 30 => 1
  | 13, 36 => 4
  | 13, 40 => 4
  | 13, 43 => 1
  | 15, 15 => 3
  | 16, 16 => 1
  | 18, 18 => 1
  | 20, 20 => 3
  | 21, 21 => 1
  | 22, 22 => 1
  | 23, 23 => 1
  | 25, 25 => 1
  | 28, 28 => 3
  | _, _ => 0

private theorem model10_row_0_0 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (0, 0) j = delta (0, 0) j := by
  revert j
  decide +kernel

private theorem model10_row_0_1 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (0, 1) j = delta (0, 1) j := by
  revert j
  decide +kernel

private theorem model10_row_0_2 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (0, 2) j = delta (0, 2) j := by
  revert j
  decide +kernel

private theorem model10_row_0_3 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (0, 3) j = delta (0, 3) j := by
  revert j
  decide +kernel

private theorem model10_row_0_4 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (0, 4) j = delta (0, 4) j := by
  revert j
  decide +kernel

private theorem model10_row_0_5 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (0, 5) j = delta (0, 5) j := by
  revert j
  decide +kernel

private theorem model10_row_0_6 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (0, 6) j = delta (0, 6) j := by
  revert j
  decide +kernel

private theorem model10_row_0_7 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (0, 7) j = delta (0, 7) j := by
  revert j
  decide +kernel

private theorem model10_row_0_8 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (0, 8) j = delta (0, 8) j := by
  revert j
  decide +kernel

private theorem model10_row_0_9 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (0, 9) j = delta (0, 9) j := by
  revert j
  decide +kernel

private theorem model10_row_1_0 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (1, 0) j = delta (1, 0) j := by
  revert j
  decide +kernel

private theorem model10_row_1_1 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (1, 1) j = delta (1, 1) j := by
  revert j
  decide +kernel

private theorem model10_row_1_2 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (1, 2) j = delta (1, 2) j := by
  revert j
  decide +kernel

private theorem model10_row_1_3 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (1, 3) j = delta (1, 3) j := by
  revert j
  decide +kernel

private theorem model10_row_1_4 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (1, 4) j = delta (1, 4) j := by
  revert j
  decide +kernel

private theorem model10_row_1_5 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (1, 5) j = delta (1, 5) j := by
  revert j
  decide +kernel

private theorem model10_row_1_6 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (1, 6) j = delta (1, 6) j := by
  revert j
  decide +kernel

private theorem model10_row_1_7 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (1, 7) j = delta (1, 7) j := by
  revert j
  decide +kernel

private theorem model10_row_1_8 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (1, 8) j = delta (1, 8) j := by
  revert j
  decide +kernel

private theorem model10_row_1_9 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (1, 9) j = delta (1, 9) j := by
  revert j
  decide +kernel

private theorem model10_row_2_0 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (2, 0) j = delta (2, 0) j := by
  revert j
  decide +kernel

private theorem model10_row_2_1 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (2, 1) j = delta (2, 1) j := by
  revert j
  decide +kernel

private theorem model10_row_2_2 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (2, 2) j = delta (2, 2) j := by
  revert j
  decide +kernel

private theorem model10_row_2_3 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (2, 3) j = delta (2, 3) j := by
  revert j
  decide +kernel

private theorem model10_row_2_4 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (2, 4) j = delta (2, 4) j := by
  revert j
  decide +kernel

private theorem model10_row_2_5 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (2, 5) j = delta (2, 5) j := by
  revert j
  decide +kernel

private theorem model10_row_2_6 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (2, 6) j = delta (2, 6) j := by
  revert j
  decide +kernel

private theorem model10_row_2_7 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (2, 7) j = delta (2, 7) j := by
  revert j
  decide +kernel

private theorem model10_row_2_8 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (2, 8) j = delta (2, 8) j := by
  revert j
  decide +kernel

private theorem model10_row_2_9 (j : Coordinate 10) :
    certificateEntry 5 permutation10 residual10 extract10 correct10
      (2, 9) j = delta (2, 9) j := by
  revert j
  decide +kernel

private theorem table10_cocycleCertificate :
    HasCocycleCertificate 5 permutation10 residual10 := by
  refine ⟨extract10, correct10, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model10_row_0_0 j
    · exact model10_row_0_1 j
    · exact model10_row_0_2 j
    · exact model10_row_0_3 j
    · exact model10_row_0_4 j
    · exact model10_row_0_5 j
    · exact model10_row_0_6 j
    · exact model10_row_0_7 j
    · exact model10_row_0_8 j
    · exact model10_row_0_9 j
  · fin_cases i
    · exact model10_row_1_0 j
    · exact model10_row_1_1 j
    · exact model10_row_1_2 j
    · exact model10_row_1_3 j
    · exact model10_row_1_4 j
    · exact model10_row_1_5 j
    · exact model10_row_1_6 j
    · exact model10_row_1_7 j
    · exact model10_row_1_8 j
    · exact model10_row_1_9 j
  · fin_cases i
    · exact model10_row_2_0 j
    · exact model10_row_2_1 j
    · exact model10_row_2_2 j
    · exact model10_row_2_3 j
    · exact model10_row_2_4 j
    · exact model10_row_2_5 j
    · exact model10_row_2_6 j
    · exact model10_row_2_7 j
    · exact model10_row_2_8 j
    · exact model10_row_2_9 j

theorem model10_cocycleCertificate :
    HasCocycleCertificate 5
      (generatorPermutation model10.x model10.y model10.z) residual10 := by
  rw [← permutation10_eq_model]
  exact table10_cocycleCertificate

end

end Submission.Section7LowIndexCertificates

