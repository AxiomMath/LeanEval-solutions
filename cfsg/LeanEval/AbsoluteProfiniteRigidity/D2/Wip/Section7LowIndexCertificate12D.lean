module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 12D. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward12D (g : Generator) (i : Fin 12) : Fin 12 :=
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
  | 0, 9 => 10
  | 0, 10 => 11
  | 0, 11 => 9
  | 1, 0 => 3
  | 1, 1 => 6
  | 1, 2 => 9
  | 1, 3 => 0
  | 1, 4 => 11
  | 1, 5 => 7
  | 1, 6 => 1
  | 1, 7 => 5
  | 1, 8 => 10
  | 1, 9 => 2
  | 1, 10 => 8
  | 1, 11 => 4
  | 2, 0 => 3
  | 2, 1 => 6
  | 2, 2 => 10
  | 2, 3 => 0
  | 2, 4 => 9
  | 2, 5 => 7
  | 2, 6 => 1
  | 2, 7 => 5
  | 2, 8 => 11
  | 2, 9 => 4
  | 2, 10 => 2
  | 2, 11 => 8
  | _, _ => i

def backward12D (g : Generator) (i : Fin 12) : Fin 12 :=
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
  | 0, 9 => 11
  | 0, 10 => 9
  | 0, 11 => 10
  | 1, 0 => 3
  | 1, 1 => 6
  | 1, 2 => 9
  | 1, 3 => 0
  | 1, 4 => 11
  | 1, 5 => 7
  | 1, 6 => 1
  | 1, 7 => 5
  | 1, 8 => 10
  | 1, 9 => 2
  | 1, 10 => 8
  | 1, 11 => 4
  | 2, 0 => 3
  | 2, 1 => 6
  | 2, 2 => 10
  | 2, 3 => 0
  | 2, 4 => 9
  | 2, 5 => 7
  | 2, 6 => 1
  | 2, 7 => 5
  | 2, 8 => 11
  | 2, 9 => 4
  | 2, 10 => 2
  | 2, 11 => 8
  | _, _ => i

def tablePermutation12D (g : Generator) : Equiv.Perm (Fin 12) where
  toFun := forward12D g
  invFun := backward12D g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation12D : Generator → Equiv.Perm (Fin 12) :=
  tablePermutation12D

theorem permutation12D_eq_model :
    permutation12D = generatorPermutation model12D.x model12D.y model12D.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

def residual12D : Coordinate 12 → ZMod 7 := fun i ↦
  match coordinateIndex 12 i with
  | _ => 0

def extract12D : Matrix (Parameter 12) (Coordinate 12) (ZMod 7) := fun i j ↦
  match parameterIndex 12 i, coordinateIndex 12 j with
  | 0, 5 => 1
  | 0, 7 => 6
  | 0, 27 => 1
  | 0, 31 => 1
  | 0, 35 => 1
  | 1, 8 => 1
  | 1, 30 => 1
  | 1, 35 => 1
  | 2, 22 => 6
  | 2, 34 => 1
  | 2, 35 => 1
  | 3, 5 => 1
  | 3, 7 => 6
  | 3, 31 => 1
  | 3, 35 => 1
  | 4, 23 => 1
  | 5, 7 => 6
  | 5, 31 => 1
  | 5, 35 => 1
  | 6, 8 => 1
  | 6, 35 => 1
  | 7, 7 => 6
  | 7, 35 => 1
  | 8, 35 => 1
  | 9, 23 => 1
  | 9, 33 => 6
  | 10, 22 => 6
  | 10, 35 => 1
  | _, _ => 0

def correct12D : Matrix (Coordinate 12) (Fin 6 × Fin 12) (ZMod 7) := fun i j ↦
  match coordinateIndex 12 i, equationIndex 12 j with
  | 0, 6 => 6
  | 0, 24 => 1
  | 0, 29 => 1
  | 0, 49 => 6
  | 1, 9 => 2
  | 1, 13 => 3
  | 1, 14 => 5
  | 1, 20 => 3
  | 1, 24 => 2
  | 1, 25 => 1
  | 1, 26 => 4
  | 1, 28 => 2
  | 1, 36 => 2
  | 1, 38 => 4
  | 1, 48 => 5
  | 1, 50 => 2
  | 1, 60 => 4
  | 1, 61 => 6
  | 1, 62 => 5
  | 2, 0 => 1
  | 2, 6 => 1
  | 2, 9 => 5
  | 2, 13 => 4
  | 2, 14 => 2
  | 2, 20 => 4
  | 2, 24 => 4
  | 2, 25 => 6
  | 2, 26 => 3
  | 2, 28 => 5
  | 2, 29 => 6
  | 2, 36 => 5
  | 2, 38 => 3
  | 2, 48 => 2
  | 2, 49 => 1
  | 2, 50 => 5
  | 2, 60 => 3
  | 2, 61 => 1
  | 2, 62 => 2
  | 3, 0 => 6
  | 3, 6 => 6
  | 3, 9 => 4
  | 3, 13 => 5
  | 3, 14 => 3
  | 3, 20 => 5
  | 3, 24 => 5
  | 3, 25 => 1
  | 3, 26 => 3
  | 3, 28 => 5
  | 3, 29 => 1
  | 3, 32 => 1
  | 3, 36 => 4
  | 3, 38 => 2
  | 3, 48 => 2
  | 3, 49 => 6
  | 3, 50 => 4
  | 3, 60 => 1
  | 3, 61 => 3
  | 3, 62 => 2
  | 4, 0 => 1
  | 4, 3 => 1
  | 4, 6 => 1
  | 4, 9 => 3
  | 4, 13 => 2
  | 4, 14 => 4
  | 4, 20 => 2
  | 4, 24 => 2
  | 4, 25 => 6
  | 4, 26 => 4
  | 4, 28 => 2
  | 4, 29 => 6
  | 4, 32 => 6
  | 4, 36 => 3
  | 4, 38 => 5
  | 4, 48 => 5
  | 4, 49 => 1
  | 4, 50 => 3
  | 4, 60 => 6
  | 4, 61 => 4
  | 4, 62 => 5
  | 6, 6 => 1
  | 9, 9 => 5
  | 9, 13 => 5
  | 9, 14 => 2
  | 9, 20 => 5
  | 9, 24 => 5
  | 9, 26 => 2
  | 9, 28 => 4
  | 9, 32 => 6
  | 9, 36 => 5
  | 9, 38 => 2
  | 9, 48 => 2
  | 9, 50 => 5
  | 9, 60 => 3
  | 9, 61 => 3
  | 9, 62 => 3
  | 10, 9 => 5
  | 10, 13 => 4
  | 10, 14 => 2
  | 10, 20 => 4
  | 10, 24 => 5
  | 10, 26 => 3
  | 10, 28 => 5
  | 10, 32 => 1
  | 10, 36 => 5
  | 10, 38 => 3
  | 10, 48 => 2
  | 10, 50 => 4
  | 10, 60 => 3
  | 10, 61 => 1
  | 10, 62 => 2
  | 11, 9 => 5
  | 11, 13 => 5
  | 11, 14 => 3
  | 11, 20 => 5
  | 11, 24 => 4
  | 11, 26 => 2
  | 11, 28 => 5
  | 11, 36 => 4
  | 11, 38 => 2
  | 11, 48 => 3
  | 11, 50 => 5
  | 11, 60 => 1
  | 11, 61 => 3
  | 11, 62 => 2
  | 12, 12 => 1
  | 12, 24 => 1
  | 12, 60 => 2
  | 13, 13 => 1
  | 13, 25 => 1
  | 13, 61 => 2
  | 14, 14 => 1
  | 14, 26 => 1
  | 14, 28 => 1
  | 14, 32 => 1
  | 14, 62 => 6
  | 15, 24 => 6
  | 15, 60 => 5
  | 16, 16 => 1
  | 17, 12 => 6
  | 17, 25 => 1
  | 17, 29 => 1
  | 17, 37 => 1
  | 17, 49 => 6
  | 17, 60 => 5
  | 17, 61 => 2
  | 18, 25 => 6
  | 18, 61 => 5
  | 19, 12 => 1
  | 19, 17 => 1
  | 19, 25 => 6
  | 19, 29 => 6
  | 19, 37 => 6
  | 19, 49 => 1
  | 19, 60 => 2
  | 19, 61 => 5
  | 20, 20 => 1
  | 21, 26 => 6
  | 21, 28 => 6
  | 21, 32 => 6
  | 21, 62 => 1
  | 24, 24 => 1
  | 25, 25 => 1
  | 26, 26 => 1
  | 28, 28 => 1
  | 29, 29 => 1
  | 32, 32 => 1
  | _, _ => 0

end

end Submission.Section7LowIndexCertificates

/- The row computations and assembly live in the split `Rows`/`Proof`
modules so each kernel reduction remains small. -/

/-
private theorem model12D_row_0_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (0, 0) j = delta (0, 0) j := by
  revert j
  decide +kernel

private theorem model12D_row_0_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (0, 1) j = delta (0, 1) j := by
  revert j
  decide +kernel

private theorem model12D_row_0_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (0, 2) j = delta (0, 2) j := by
  revert j
  decide +kernel

private theorem model12D_row_0_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (0, 3) j = delta (0, 3) j := by
  revert j
  decide +kernel

private theorem model12D_row_0_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (0, 4) j = delta (0, 4) j := by
  revert j
  decide +kernel

private theorem model12D_row_0_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (0, 5) j = delta (0, 5) j := by
  revert j
  decide +kernel

private theorem model12D_row_0_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (0, 6) j = delta (0, 6) j := by
  revert j
  decide +kernel

private theorem model12D_row_0_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (0, 7) j = delta (0, 7) j := by
  revert j
  decide +kernel

private theorem model12D_row_0_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (0, 8) j = delta (0, 8) j := by
  revert j
  decide +kernel

private theorem model12D_row_0_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (0, 9) j = delta (0, 9) j := by
  revert j
  decide +kernel

private theorem model12D_row_0_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (0, 10) j = delta (0, 10) j := by
  revert j
  decide +kernel

private theorem model12D_row_0_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (0, 11) j = delta (0, 11) j := by
  revert j
  decide +kernel

private theorem model12D_row_1_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (1, 0) j = delta (1, 0) j := by
  revert j
  decide +kernel

private theorem model12D_row_1_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (1, 1) j = delta (1, 1) j := by
  revert j
  decide +kernel

private theorem model12D_row_1_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (1, 2) j = delta (1, 2) j := by
  revert j
  decide +kernel

private theorem model12D_row_1_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (1, 3) j = delta (1, 3) j := by
  revert j
  decide +kernel

private theorem model12D_row_1_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (1, 4) j = delta (1, 4) j := by
  revert j
  decide +kernel

private theorem model12D_row_1_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (1, 5) j = delta (1, 5) j := by
  revert j
  decide +kernel

private theorem model12D_row_1_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (1, 6) j = delta (1, 6) j := by
  revert j
  decide +kernel

private theorem model12D_row_1_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (1, 7) j = delta (1, 7) j := by
  revert j
  decide +kernel

private theorem model12D_row_1_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (1, 8) j = delta (1, 8) j := by
  revert j
  decide +kernel

private theorem model12D_row_1_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (1, 9) j = delta (1, 9) j := by
  revert j
  decide +kernel

private theorem model12D_row_1_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (1, 10) j = delta (1, 10) j := by
  revert j
  decide +kernel

private theorem model12D_row_1_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (1, 11) j = delta (1, 11) j := by
  revert j
  decide +kernel

private theorem model12D_row_2_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (2, 0) j = delta (2, 0) j := by
  revert j
  decide +kernel

private theorem model12D_row_2_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (2, 1) j = delta (2, 1) j := by
  revert j
  decide +kernel

private theorem model12D_row_2_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (2, 2) j = delta (2, 2) j := by
  revert j
  decide +kernel

private theorem model12D_row_2_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (2, 3) j = delta (2, 3) j := by
  revert j
  decide +kernel

private theorem model12D_row_2_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (2, 4) j = delta (2, 4) j := by
  revert j
  decide +kernel

private theorem model12D_row_2_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (2, 5) j = delta (2, 5) j := by
  revert j
  decide +kernel

private theorem model12D_row_2_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (2, 6) j = delta (2, 6) j := by
  revert j
  decide +kernel

private theorem model12D_row_2_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (2, 7) j = delta (2, 7) j := by
  revert j
  decide +kernel

private theorem model12D_row_2_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (2, 8) j = delta (2, 8) j := by
  revert j
  decide +kernel

private theorem model12D_row_2_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (2, 9) j = delta (2, 9) j := by
  revert j
  decide +kernel

private theorem model12D_row_2_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (2, 10) j = delta (2, 10) j := by
  revert j
  decide +kernel

private theorem model12D_row_2_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12D residual12D extract12D correct12D
      (2, 11) j = delta (2, 11) j := by
  revert j
  decide +kernel

private theorem table12D_cocycleCertificate :
    HasCocycleCertificate 7 permutation12D residual12D := by
  refine ⟨extract12D, correct12D, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model12D_row_0_0 j
    · exact model12D_row_0_1 j
    · exact model12D_row_0_2 j
    · exact model12D_row_0_3 j
    · exact model12D_row_0_4 j
    · exact model12D_row_0_5 j
    · exact model12D_row_0_6 j
    · exact model12D_row_0_7 j
    · exact model12D_row_0_8 j
    · exact model12D_row_0_9 j
    · exact model12D_row_0_10 j
    · exact model12D_row_0_11 j
  · fin_cases i
    · exact model12D_row_1_0 j
    · exact model12D_row_1_1 j
    · exact model12D_row_1_2 j
    · exact model12D_row_1_3 j
    · exact model12D_row_1_4 j
    · exact model12D_row_1_5 j
    · exact model12D_row_1_6 j
    · exact model12D_row_1_7 j
    · exact model12D_row_1_8 j
    · exact model12D_row_1_9 j
    · exact model12D_row_1_10 j
    · exact model12D_row_1_11 j
  · fin_cases i
    · exact model12D_row_2_0 j
    · exact model12D_row_2_1 j
    · exact model12D_row_2_2 j
    · exact model12D_row_2_3 j
    · exact model12D_row_2_4 j
    · exact model12D_row_2_5 j
    · exact model12D_row_2_6 j
    · exact model12D_row_2_7 j
    · exact model12D_row_2_8 j
    · exact model12D_row_2_9 j
    · exact model12D_row_2_10 j
    · exact model12D_row_2_11 j

theorem model12D_cocycleCertificate :
    HasCocycleCertificate 7
      (generatorPermutation model12D.x model12D.y model12D.z) residual12D := by
  rw [← permutation12D_eq_model]
  exact table12D_cocycleCertificate

end

end Submission.Section7LowIndexCertificates
-/
