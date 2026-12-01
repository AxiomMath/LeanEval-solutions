module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 7C. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward7C (g : Generator) (i : Fin 7) : Fin 7 :=
  match g.val, i.val with
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => 0
  | 0, 3 => 4
  | 0, 4 => 5
  | 0, 5 => 3
  | 0, 6 => 6
  | 1, 0 => 0
  | 1, 1 => 3
  | 1, 2 => 4
  | 1, 3 => 1
  | 1, 4 => 2
  | 1, 5 => 5
  | 1, 6 => 6
  | 2, 0 => 0
  | 2, 1 => 1
  | 2, 2 => 2
  | 2, 3 => 5
  | 2, 4 => 6
  | 2, 5 => 3
  | 2, 6 => 4
  | _, _ => i

def backward7C (g : Generator) (i : Fin 7) : Fin 7 :=
  match g.val, i.val with
  | 0, 0 => 2
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 5
  | 0, 4 => 3
  | 0, 5 => 4
  | 0, 6 => 6
  | 1, 0 => 0
  | 1, 1 => 3
  | 1, 2 => 4
  | 1, 3 => 1
  | 1, 4 => 2
  | 1, 5 => 5
  | 1, 6 => 6
  | 2, 0 => 0
  | 2, 1 => 1
  | 2, 2 => 2
  | 2, 3 => 5
  | 2, 4 => 6
  | 2, 5 => 3
  | 2, 6 => 4
  | _, _ => i

def tablePermutation7C (g : Generator) : Equiv.Perm (Fin 7) where
  toFun := forward7C g
  invFun := backward7C g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation7C : Generator → Equiv.Perm (Fin 7) :=
  tablePermutation7C

private theorem permutation7C_eq_model :
    permutation7C = generatorPermutation model7C.x model7C.y model7C.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

def residual7C : Coordinate 7 → ZMod 2 := fun i ↦
  match coordinateIndex 7 i with
  | 0 => 1
  | 1 => 1
  | 7 => 1
  | 12 => 1
  | 14 => 1
  | 15 => 1
  | _ => 0

def extract7C : Matrix (Parameter 7) (Coordinate 7) (ZMod 2) := fun i j ↦
  match parameterIndex 7 i, coordinateIndex 7 j with
  | 0, 2 => 1
  | 0, 11 => 1
  | 0, 20 => 1
  | 1, 4 => 1
  | 1, 10 => 1
  | 1, 19 => 1
  | 1, 20 => 1
  | 2, 11 => 1
  | 2, 20 => 1
  | 3, 4 => 1
  | 3, 19 => 1
  | 3, 20 => 1
  | 4, 20 => 1
  | 5, 4 => 1
  | 5, 20 => 1
  | 7, 15 => 1
  | _, _ => 0

def correct7C : Matrix (Coordinate 7) (Fin 6 × Fin 7) (ZMod 2) := fun i j ↦
  match coordinateIndex 7 i, equationIndex 7 j with
  | 0, 0 => 1
  | 0, 17 => 1
  | 0, 23 => 1
  | 0, 31 => 1
  | 0, 36 => 1
  | 1, 17 => 1
  | 1, 23 => 1
  | 1, 31 => 1
  | 1, 36 => 1
  | 3, 3 => 1
  | 3, 31 => 1
  | 5, 31 => 1
  | 6, 6 => 1
  | 7, 0 => 1
  | 7, 3 => 1
  | 7, 9 => 1
  | 7, 17 => 1
  | 7, 21 => 1
  | 7, 23 => 1
  | 7, 36 => 1
  | 8, 8 => 1
  | 9, 9 => 1
  | 12, 8 => 1
  | 12, 17 => 1
  | 12, 36 => 1
  | 13, 6 => 1
  | 13, 27 => 1
  | 14, 0 => 1
  | 14, 3 => 1
  | 14, 9 => 1
  | 14, 17 => 1
  | 14, 21 => 1
  | 14, 23 => 1
  | 14, 35 => 1
  | 14, 36 => 1
  | 16, 3 => 1
  | 16, 9 => 1
  | 16, 17 => 1
  | 16, 21 => 1
  | 16, 23 => 1
  | 16, 28 => 1
  | 16, 35 => 1
  | 16, 36 => 1
  | 17, 17 => 1
  | 18, 18 => 1
  | _, _ => 0

private theorem model7C_row_0_0 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (0, 0) j = delta (0, 0) j := by
  revert j
  decide +kernel

private theorem model7C_row_0_1 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (0, 1) j = delta (0, 1) j := by
  revert j
  decide +kernel

private theorem model7C_row_0_2 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (0, 2) j = delta (0, 2) j := by
  revert j
  decide +kernel

private theorem model7C_row_0_3 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (0, 3) j = delta (0, 3) j := by
  revert j
  decide +kernel

private theorem model7C_row_0_4 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (0, 4) j = delta (0, 4) j := by
  revert j
  decide +kernel

private theorem model7C_row_0_5 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (0, 5) j = delta (0, 5) j := by
  revert j
  decide +kernel

private theorem model7C_row_0_6 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (0, 6) j = delta (0, 6) j := by
  revert j
  decide +kernel

private theorem model7C_row_1_0 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (1, 0) j = delta (1, 0) j := by
  revert j
  decide +kernel

private theorem model7C_row_1_1 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (1, 1) j = delta (1, 1) j := by
  revert j
  decide +kernel

private theorem model7C_row_1_2 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (1, 2) j = delta (1, 2) j := by
  revert j
  decide +kernel

private theorem model7C_row_1_3 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (1, 3) j = delta (1, 3) j := by
  revert j
  decide +kernel

private theorem model7C_row_1_4 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (1, 4) j = delta (1, 4) j := by
  revert j
  decide +kernel

private theorem model7C_row_1_5 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (1, 5) j = delta (1, 5) j := by
  revert j
  decide +kernel

private theorem model7C_row_1_6 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (1, 6) j = delta (1, 6) j := by
  revert j
  decide +kernel

private theorem model7C_row_2_0 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (2, 0) j = delta (2, 0) j := by
  revert j
  decide +kernel

private theorem model7C_row_2_1 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (2, 1) j = delta (2, 1) j := by
  revert j
  decide +kernel

private theorem model7C_row_2_2 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (2, 2) j = delta (2, 2) j := by
  revert j
  decide +kernel

private theorem model7C_row_2_3 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (2, 3) j = delta (2, 3) j := by
  revert j
  decide +kernel

private theorem model7C_row_2_4 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (2, 4) j = delta (2, 4) j := by
  revert j
  decide +kernel

private theorem model7C_row_2_5 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (2, 5) j = delta (2, 5) j := by
  revert j
  decide +kernel

private theorem model7C_row_2_6 (j : Coordinate 7) :
    certificateEntry 2 permutation7C residual7C extract7C correct7C
      (2, 6) j = delta (2, 6) j := by
  revert j
  decide +kernel

private theorem table7C_cocycleCertificate :
    HasCocycleCertificate 2 permutation7C residual7C := by
  refine ⟨extract7C, correct7C, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model7C_row_0_0 j
    · exact model7C_row_0_1 j
    · exact model7C_row_0_2 j
    · exact model7C_row_0_3 j
    · exact model7C_row_0_4 j
    · exact model7C_row_0_5 j
    · exact model7C_row_0_6 j
  · fin_cases i
    · exact model7C_row_1_0 j
    · exact model7C_row_1_1 j
    · exact model7C_row_1_2 j
    · exact model7C_row_1_3 j
    · exact model7C_row_1_4 j
    · exact model7C_row_1_5 j
    · exact model7C_row_1_6 j
  · fin_cases i
    · exact model7C_row_2_0 j
    · exact model7C_row_2_1 j
    · exact model7C_row_2_2 j
    · exact model7C_row_2_3 j
    · exact model7C_row_2_4 j
    · exact model7C_row_2_5 j
    · exact model7C_row_2_6 j

theorem model7C_cocycleCertificate :
    HasCocycleCertificate 2
      (generatorPermutation model7C.x model7C.y model7C.z) residual7C := by
  rw [← permutation7C_eq_model]
  exact table7C_cocycleCertificate

end

end Submission.Section7LowIndexCertificates

