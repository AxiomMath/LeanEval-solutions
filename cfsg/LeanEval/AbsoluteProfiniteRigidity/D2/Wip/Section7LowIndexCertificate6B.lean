module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 6B. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward6B (g : Generator) (i : Fin 6) : Fin 6 :=
  match g.val, i.val with
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => 0
  | 0, 3 => 4
  | 0, 4 => 5
  | 0, 5 => 3
  | 1, 0 => 0
  | 1, 1 => 3
  | 1, 2 => 4
  | 1, 3 => 1
  | 1, 4 => 2
  | 1, 5 => 5
  | 2, 0 => 3
  | 2, 1 => 1
  | 2, 2 => 5
  | 2, 3 => 0
  | 2, 4 => 4
  | 2, 5 => 2
  | _, _ => i

def backward6B (g : Generator) (i : Fin 6) : Fin 6 :=
  match g.val, i.val with
  | 0, 0 => 2
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 5
  | 0, 4 => 3
  | 0, 5 => 4
  | 1, 0 => 0
  | 1, 1 => 3
  | 1, 2 => 4
  | 1, 3 => 1
  | 1, 4 => 2
  | 1, 5 => 5
  | 2, 0 => 3
  | 2, 1 => 1
  | 2, 2 => 5
  | 2, 3 => 0
  | 2, 4 => 4
  | 2, 5 => 2
  | _, _ => i

def tablePermutation6B (g : Generator) : Equiv.Perm (Fin 6) where
  toFun := forward6B g
  invFun := backward6B g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation6B : Generator → Equiv.Perm (Fin 6) :=
  tablePermutation6B

private theorem permutation6B_eq_model :
    permutation6B = generatorPermutation model6B.x model6B.y model6B.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

def residual6B : Coordinate 6 → ZMod 3 := fun i ↦
  match coordinateIndex 6 i with
  | 0 => 1
  | 1 => 2
  | 3 => 2
  | 4 => 1
  | _ => 0

def extract6B : Matrix (Parameter 6) (Coordinate 6) (ZMod 3) := fun i j ↦
  match parameterIndex 6 i, coordinateIndex 6 j with
  | 0, 5 => 1
  | 0, 15 => 1
  | 1, 5 => 1
  | 1, 9 => 1
  | 2, 17 => 1
  | 3, 5 => 1
  | 4, 10 => 2
  | 4, 17 => 1
  | 6, 4 => 1
  | 6, 10 => 2
  | 6, 17 => 1
  | _, _ => 0

def correct6B : Matrix (Coordinate 6) (Fin 6 × Fin 6) (ZMod 3) := fun i j ↦
  match coordinateIndex 6 i, equationIndex 6 j with
  | 0, 6 => 2
  | 0, 8 => 1
  | 0, 14 => 2
  | 0, 16 => 1
  | 0, 18 => 2
  | 0, 24 => 1
  | 1, 0 => 1
  | 1, 3 => 1
  | 1, 6 => 1
  | 1, 8 => 2
  | 1, 18 => 1
  | 2, 3 => 2
  | 2, 14 => 1
  | 2, 16 => 2
  | 2, 24 => 2
  | 3, 3 => 1
  | 6, 6 => 2
  | 7, 7 => 1
  | 8, 8 => 1
  | 11, 11 => 2
  | 12, 12 => 1
  | 13, 13 => 2
  | 14, 14 => 1
  | 16, 16 => 2
  | _, _ => 0

private theorem model6B_row_0_0 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (0, 0) j = delta (0, 0) j := by
  revert j
  decide +kernel

private theorem model6B_row_0_1 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (0, 1) j = delta (0, 1) j := by
  revert j
  decide +kernel

private theorem model6B_row_0_2 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (0, 2) j = delta (0, 2) j := by
  revert j
  decide +kernel

private theorem model6B_row_0_3 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (0, 3) j = delta (0, 3) j := by
  revert j
  decide +kernel

private theorem model6B_row_0_4 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (0, 4) j = delta (0, 4) j := by
  revert j
  decide +kernel

private theorem model6B_row_0_5 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (0, 5) j = delta (0, 5) j := by
  revert j
  decide +kernel

private theorem model6B_row_1_0 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (1, 0) j = delta (1, 0) j := by
  revert j
  decide +kernel

private theorem model6B_row_1_1 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (1, 1) j = delta (1, 1) j := by
  revert j
  decide +kernel

private theorem model6B_row_1_2 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (1, 2) j = delta (1, 2) j := by
  revert j
  decide +kernel

private theorem model6B_row_1_3 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (1, 3) j = delta (1, 3) j := by
  revert j
  decide +kernel

private theorem model6B_row_1_4 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (1, 4) j = delta (1, 4) j := by
  revert j
  decide +kernel

private theorem model6B_row_1_5 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (1, 5) j = delta (1, 5) j := by
  revert j
  decide +kernel

private theorem model6B_row_2_0 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (2, 0) j = delta (2, 0) j := by
  revert j
  decide +kernel

private theorem model6B_row_2_1 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (2, 1) j = delta (2, 1) j := by
  revert j
  decide +kernel

private theorem model6B_row_2_2 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (2, 2) j = delta (2, 2) j := by
  revert j
  decide +kernel

private theorem model6B_row_2_3 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (2, 3) j = delta (2, 3) j := by
  revert j
  decide +kernel

private theorem model6B_row_2_4 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (2, 4) j = delta (2, 4) j := by
  revert j
  decide +kernel

private theorem model6B_row_2_5 (j : Coordinate 6) :
    certificateEntry 3 permutation6B residual6B extract6B correct6B
      (2, 5) j = delta (2, 5) j := by
  revert j
  decide +kernel

private theorem table6B_cocycleCertificate :
    HasCocycleCertificate 3 permutation6B residual6B := by
  refine ⟨extract6B, correct6B, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model6B_row_0_0 j
    · exact model6B_row_0_1 j
    · exact model6B_row_0_2 j
    · exact model6B_row_0_3 j
    · exact model6B_row_0_4 j
    · exact model6B_row_0_5 j
  · fin_cases i
    · exact model6B_row_1_0 j
    · exact model6B_row_1_1 j
    · exact model6B_row_1_2 j
    · exact model6B_row_1_3 j
    · exact model6B_row_1_4 j
    · exact model6B_row_1_5 j
  · fin_cases i
    · exact model6B_row_2_0 j
    · exact model6B_row_2_1 j
    · exact model6B_row_2_2 j
    · exact model6B_row_2_3 j
    · exact model6B_row_2_4 j
    · exact model6B_row_2_5 j

theorem model6B_cocycleCertificate :
    HasCocycleCertificate 3
      (generatorPermutation model6B.x model6B.y model6B.z) residual6B := by
  rw [← permutation6B_eq_model]
  exact table6B_cocycleCertificate

end

end Submission.Section7LowIndexCertificates

