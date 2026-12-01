module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 6A. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward6A (g : Generator) (i : Fin 6) : Fin 6 :=
  match g.val, i.val with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 0
  | 0, 3 => 4 | 0, 4 => 5 | 0, 5 => 3
  | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 4
  | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 5
  | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 4
  | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 5
  | _, _ => i

def backward6A (g : Generator) (i : Fin 6) : Fin 6 :=
  match g.val, i.val with
  | 0, 0 => 2 | 0, 1 => 0 | 0, 2 => 1
  | 0, 3 => 5 | 0, 4 => 3 | 0, 5 => 4
  | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 4
  | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 5
  | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 4
  | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 5
  | _, _ => i

def tablePermutation6A (g : Generator) : Equiv.Perm (Fin 6) where
  toFun := forward6A g
  invFun := backward6A g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation6A : Generator → Equiv.Perm (Fin 6) :=
  tablePermutation6A

private theorem permutation6A_eq_model :
    permutation6A = generatorPermutation model6A.x model6A.y model6A.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

private theorem permutation6A_apply (g : Generator) (i : Fin 6) :
    permutation6A g i = forward6A g i := by
  fin_cases g <;> fin_cases i <;> rfl

private theorem permutation6A_inv_apply (g : Generator) (i : Fin 6) :
    (permutation6A g)⁻¹ i = backward6A g i := by
  fin_cases g <;> fin_cases i <;> rfl

def residual6A : Coordinate 6 → ZMod 3 := fun i ↦
  match coordinateIndex 6 i with
  | 7 => 2
  | 8 => 2
  | 9 => 1
  | 10 => 1
  | _ => 0

def extract6A : Matrix (Parameter 6) (Coordinate 6) (ZMod 3) := fun i j ↦
  match parameterIndex 6 i, coordinateIndex 6 j with
  | 0, 2 => 1
  | 0, 4 => 2
  | 0, 16 => 1
  | 1, 5 => 1
  | 1, 15 => 1
  | 2, 4 => 2
  | 2, 16 => 1
  | 3, 5 => 1
  | 4, 4 => 2
  | 6, 10 => 1
  | 6, 16 => 2
  | _, _ => 0

def correct6A : Matrix (Coordinate 6) (Fin 6 × Fin 6) (ZMod 3) := fun i j ↦
  match coordinateIndex 6 i, equationIndex 6 j with
  | 0, 3 => 2
  | 0, 12 => 2
  | 0, 14 => 1
  | 0, 24 => 2
  | 1, 0 => 1
  | 1, 3 => 1
  | 1, 12 => 1
  | 1, 14 => 2
  | 1, 24 => 1
  | 3, 3 => 1
  | 6, 6 => 2
  | 7, 6 => 2
  | 7, 7 => 1
  | 7, 8 => 1
  | 7, 12 => 1
  | 7, 14 => 2
  | 7, 18 => 2
  | 7, 24 => 1
  | 8, 8 => 1
  | 9, 6 => 1
  | 9, 8 => 2
  | 9, 12 => 2
  | 9, 14 => 1
  | 9, 18 => 1
  | 9, 24 => 2
  | 11, 11 => 2
  | 12, 12 => 2
  | 13, 13 => 1
  | 14, 14 => 1
  | 17, 17 => 2
  | _, _ => 0

private theorem model6A_row_0_0 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (0, 0) j = delta (0, 0) j := by
  revert j
  decide +kernel

private theorem model6A_row_0_1 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (0, 1) j = delta (0, 1) j := by
  revert j
  decide +kernel

private theorem model6A_row_0_2 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (0, 2) j = delta (0, 2) j := by
  revert j
  decide +kernel

private theorem model6A_row_0_3 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (0, 3) j = delta (0, 3) j := by
  revert j
  decide +kernel

private theorem model6A_row_0_4 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (0, 4) j = delta (0, 4) j := by
  revert j
  decide +kernel

private theorem model6A_row_0_5 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (0, 5) j = delta (0, 5) j := by
  revert j
  decide +kernel

private theorem model6A_row_1_0 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (1, 0) j = delta (1, 0) j := by
  revert j
  decide +kernel

private theorem model6A_row_1_1 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (1, 1) j = delta (1, 1) j := by
  revert j
  decide +kernel

private theorem model6A_row_1_2 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (1, 2) j = delta (1, 2) j := by
  revert j
  decide +kernel

private theorem model6A_row_1_3 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (1, 3) j = delta (1, 3) j := by
  revert j
  decide +kernel

private theorem model6A_row_1_4 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (1, 4) j = delta (1, 4) j := by
  revert j
  decide +kernel

private theorem model6A_row_1_5 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (1, 5) j = delta (1, 5) j := by
  revert j
  decide +kernel

private theorem model6A_row_2_0 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (2, 0) j = delta (2, 0) j := by
  revert j
  decide +kernel

private theorem model6A_row_2_1 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (2, 1) j = delta (2, 1) j := by
  revert j
  decide +kernel

private theorem model6A_row_2_2 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (2, 2) j = delta (2, 2) j := by
  revert j
  decide +kernel

private theorem model6A_row_2_3 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (2, 3) j = delta (2, 3) j := by
  revert j
  decide +kernel

private theorem model6A_row_2_4 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (2, 4) j = delta (2, 4) j := by
  revert j
  decide +kernel

private theorem model6A_row_2_5 (j : Coordinate 6) :
    certificateEntry 3 permutation6A residual6A extract6A correct6A
      (2, 5) j = delta (2, 5) j := by
  revert j
  decide +kernel

private theorem table6A_cocycleCertificate :
    HasCocycleCertificate 3 permutation6A residual6A := by
  refine ⟨extract6A, correct6A, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model6A_row_0_0 j
    · exact model6A_row_0_1 j
    · exact model6A_row_0_2 j
    · exact model6A_row_0_3 j
    · exact model6A_row_0_4 j
    · exact model6A_row_0_5 j
  · fin_cases i
    · exact model6A_row_1_0 j
    · exact model6A_row_1_1 j
    · exact model6A_row_1_2 j
    · exact model6A_row_1_3 j
    · exact model6A_row_1_4 j
    · exact model6A_row_1_5 j
  · fin_cases i
    · exact model6A_row_2_0 j
    · exact model6A_row_2_1 j
    · exact model6A_row_2_2 j
    · exact model6A_row_2_3 j
    · exact model6A_row_2_4 j
    · exact model6A_row_2_5 j

theorem model6A_cocycleCertificate :
    HasCocycleCertificate 3
      (generatorPermutation model6A.x model6A.y model6A.z) residual6A := by
  rw [← permutation6A_eq_model]
  exact table6A_cocycleCertificate

end

end Submission.Section7LowIndexCertificates

