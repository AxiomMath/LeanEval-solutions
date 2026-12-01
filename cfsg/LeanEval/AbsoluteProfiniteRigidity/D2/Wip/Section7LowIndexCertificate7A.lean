module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 7A. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward7A (g : Generator) (i : Fin 7) : Fin 7 :=
  match g.val, i.val with
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => 0
  | 0, 3 => 4
  | 0, 4 => 5
  | 0, 5 => 3
  | 0, 6 => 6
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 2
  | 1, 3 => 4
  | 1, 4 => 3
  | 1, 5 => 6
  | 1, 6 => 5
  | 2, 0 => 0
  | 2, 1 => 4
  | 2, 2 => 5
  | 2, 3 => 3
  | 2, 4 => 1
  | 2, 5 => 2
  | 2, 6 => 6
  | _, _ => i

def backward7A (g : Generator) (i : Fin 7) : Fin 7 :=
  match g.val, i.val with
  | 0, 0 => 2
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 5
  | 0, 4 => 3
  | 0, 5 => 4
  | 0, 6 => 6
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 2
  | 1, 3 => 4
  | 1, 4 => 3
  | 1, 5 => 6
  | 1, 6 => 5
  | 2, 0 => 0
  | 2, 1 => 4
  | 2, 2 => 5
  | 2, 3 => 3
  | 2, 4 => 1
  | 2, 5 => 2
  | 2, 6 => 6
  | _, _ => i

def tablePermutation7A (g : Generator) : Equiv.Perm (Fin 7) where
  toFun := forward7A g
  invFun := backward7A g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation7A : Generator → Equiv.Perm (Fin 7) :=
  tablePermutation7A

private theorem permutation7A_eq_model :
    permutation7A = generatorPermutation model7A.x model7A.y model7A.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

def residual7A : Coordinate 7 → ZMod 2 := fun i ↦
  match coordinateIndex 7 i with
  | 0 => 1
  | 1 => 1
  | 7 => 1
  | 8 => 1
  | 14 => 1
  | 17 => 1
  | _ => 0

def extract7A : Matrix (Parameter 7) (Coordinate 7) (ZMod 2) := fun i j ↦
  match parameterIndex 7 i, coordinateIndex 7 j with
  | 0, 2 => 1
  | 0, 13 => 1
  | 0, 19 => 1
  | 1, 5 => 1
  | 1, 11 => 1
  | 1, 13 => 1
  | 1, 18 => 1
  | 2, 13 => 1
  | 2, 19 => 1
  | 3, 5 => 1
  | 3, 13 => 1
  | 4, 5 => 1
  | 4, 11 => 1
  | 4, 13 => 1
  | 5, 13 => 1
  | 7, 17 => 1
  | _, _ => 0

def correct7A : Matrix (Coordinate 7) (Fin 6 × Fin 7) (ZMod 2) := fun i j ↦
  match coordinateIndex 7 i, equationIndex 7 j with
  | 0, 0 => 1
  | 0, 3 => 1
  | 0, 6 => 1
  | 0, 12 => 1
  | 0, 15 => 1
  | 0, 24 => 1
  | 0, 30 => 1
  | 1, 3 => 1
  | 1, 6 => 1
  | 1, 12 => 1
  | 1, 15 => 1
  | 1, 24 => 1
  | 1, 30 => 1
  | 3, 3 => 1
  | 3, 6 => 1
  | 3, 12 => 1
  | 3, 24 => 1
  | 4, 6 => 1
  | 4, 12 => 1
  | 4, 24 => 1
  | 6, 6 => 1
  | 7, 0 => 1
  | 7, 3 => 1
  | 7, 15 => 1
  | 7, 16 => 1
  | 7, 28 => 1
  | 7, 30 => 1
  | 7, 35 => 1
  | 8, 10 => 1
  | 8, 15 => 1
  | 8, 36 => 1
  | 9, 3 => 1
  | 9, 10 => 1
  | 9, 16 => 1
  | 9, 21 => 1
  | 9, 28 => 1
  | 9, 30 => 1
  | 9, 35 => 1
  | 9, 36 => 1
  | 10, 10 => 1
  | 12, 12 => 1
  | 14, 0 => 1
  | 14, 3 => 1
  | 14, 15 => 1
  | 14, 16 => 1
  | 14, 28 => 1
  | 14, 30 => 1
  | 15, 15 => 1
  | 16, 16 => 1
  | 20, 6 => 1
  | 20, 34 => 1
  | _, _ => 0

private theorem model7A_row_0_0 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (0, 0) j = delta (0, 0) j := by
  revert j
  decide +kernel

private theorem model7A_row_0_1 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (0, 1) j = delta (0, 1) j := by
  revert j
  decide +kernel

private theorem model7A_row_0_2 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (0, 2) j = delta (0, 2) j := by
  revert j
  decide +kernel

private theorem model7A_row_0_3 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (0, 3) j = delta (0, 3) j := by
  revert j
  decide +kernel

private theorem model7A_row_0_4 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (0, 4) j = delta (0, 4) j := by
  revert j
  decide +kernel

private theorem model7A_row_0_5 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (0, 5) j = delta (0, 5) j := by
  revert j
  decide +kernel

private theorem model7A_row_0_6 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (0, 6) j = delta (0, 6) j := by
  revert j
  decide +kernel

private theorem model7A_row_1_0 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (1, 0) j = delta (1, 0) j := by
  revert j
  decide +kernel

private theorem model7A_row_1_1 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (1, 1) j = delta (1, 1) j := by
  revert j
  decide +kernel

private theorem model7A_row_1_2 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (1, 2) j = delta (1, 2) j := by
  revert j
  decide +kernel

private theorem model7A_row_1_3 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (1, 3) j = delta (1, 3) j := by
  revert j
  decide +kernel

private theorem model7A_row_1_4 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (1, 4) j = delta (1, 4) j := by
  revert j
  decide +kernel

private theorem model7A_row_1_5 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (1, 5) j = delta (1, 5) j := by
  revert j
  decide +kernel

private theorem model7A_row_1_6 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (1, 6) j = delta (1, 6) j := by
  revert j
  decide +kernel

private theorem model7A_row_2_0 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (2, 0) j = delta (2, 0) j := by
  revert j
  decide +kernel

private theorem model7A_row_2_1 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (2, 1) j = delta (2, 1) j := by
  revert j
  decide +kernel

private theorem model7A_row_2_2 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (2, 2) j = delta (2, 2) j := by
  revert j
  decide +kernel

private theorem model7A_row_2_3 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (2, 3) j = delta (2, 3) j := by
  revert j
  decide +kernel

private theorem model7A_row_2_4 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (2, 4) j = delta (2, 4) j := by
  revert j
  decide +kernel

private theorem model7A_row_2_5 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (2, 5) j = delta (2, 5) j := by
  revert j
  decide +kernel

private theorem model7A_row_2_6 (j : Coordinate 7) :
    certificateEntry 2 permutation7A residual7A extract7A correct7A
      (2, 6) j = delta (2, 6) j := by
  revert j
  decide +kernel

private theorem table7A_cocycleCertificate :
    HasCocycleCertificate 2 permutation7A residual7A := by
  refine ⟨extract7A, correct7A, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model7A_row_0_0 j
    · exact model7A_row_0_1 j
    · exact model7A_row_0_2 j
    · exact model7A_row_0_3 j
    · exact model7A_row_0_4 j
    · exact model7A_row_0_5 j
    · exact model7A_row_0_6 j
  · fin_cases i
    · exact model7A_row_1_0 j
    · exact model7A_row_1_1 j
    · exact model7A_row_1_2 j
    · exact model7A_row_1_3 j
    · exact model7A_row_1_4 j
    · exact model7A_row_1_5 j
    · exact model7A_row_1_6 j
  · fin_cases i
    · exact model7A_row_2_0 j
    · exact model7A_row_2_1 j
    · exact model7A_row_2_2 j
    · exact model7A_row_2_3 j
    · exact model7A_row_2_4 j
    · exact model7A_row_2_5 j
    · exact model7A_row_2_6 j

theorem model7A_cocycleCertificate :
    HasCocycleCertificate 2
      (generatorPermutation model7A.x model7A.y model7A.z) residual7A := by
  rw [← permutation7A_eq_model]
  exact table7A_cocycleCertificate

end

end Submission.Section7LowIndexCertificates

