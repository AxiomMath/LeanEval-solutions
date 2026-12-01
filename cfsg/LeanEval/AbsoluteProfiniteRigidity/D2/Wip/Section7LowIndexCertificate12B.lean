module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 12B. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward12B (g : Generator) (i : Fin 12) : Fin 12 :=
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
  | 1, 0 => 0
  | 1, 1 => 3
  | 1, 2 => 4
  | 1, 3 => 1
  | 1, 4 => 2
  | 1, 5 => 5
  | 1, 6 => 6
  | 1, 7 => 9
  | 1, 8 => 10
  | 1, 9 => 7
  | 1, 10 => 8
  | 1, 11 => 11
  | 2, 0 => 7
  | 2, 1 => 1
  | 2, 2 => 6
  | 2, 3 => 11
  | 2, 4 => 4
  | 2, 5 => 10
  | 2, 6 => 2
  | 2, 7 => 0
  | 2, 8 => 8
  | 2, 9 => 9
  | 2, 10 => 5
  | 2, 11 => 3
  | _, _ => i

def backward12B (g : Generator) (i : Fin 12) : Fin 12 :=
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
  | 1, 0 => 0
  | 1, 1 => 3
  | 1, 2 => 4
  | 1, 3 => 1
  | 1, 4 => 2
  | 1, 5 => 5
  | 1, 6 => 6
  | 1, 7 => 9
  | 1, 8 => 10
  | 1, 9 => 7
  | 1, 10 => 8
  | 1, 11 => 11
  | 2, 0 => 7
  | 2, 1 => 1
  | 2, 2 => 6
  | 2, 3 => 11
  | 2, 4 => 4
  | 2, 5 => 10
  | 2, 6 => 2
  | 2, 7 => 0
  | 2, 8 => 8
  | 2, 9 => 9
  | 2, 10 => 5
  | 2, 11 => 3
  | _, _ => i

def tablePermutation12B (g : Generator) : Equiv.Perm (Fin 12) where
  toFun := forward12B g
  invFun := backward12B g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation12B : Generator → Equiv.Perm (Fin 12) :=
  tablePermutation12B

theorem permutation12B_eq_model :
    permutation12B = generatorPermutation model12B.x model12B.y model12B.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

def residual12B : Coordinate 12 → ZMod 7 := fun i ↦
  match coordinateIndex 12 i with
  | 0 => 1
  | 1 => 6
  | 3 => 6
  | 4 => 1
  | _ => 0

def extract12B : Matrix (Parameter 12) (Coordinate 12) (ZMod 7) := fun i j ↦
  match parameterIndex 12 i, coordinateIndex 12 j with
  | 0, 11 => 1
  | 0, 21 => 1
  | 0, 31 => 1
  | 1, 15 => 1
  | 1, 35 => 1
  | 2, 8 => 1
  | 2, 10 => 6
  | 2, 22 => 1
  | 2, 30 => 1
  | 3, 35 => 1
  | 4, 8 => 1
  | 4, 10 => 6
  | 4, 16 => 6
  | 4, 22 => 1
  | 4, 30 => 1
  | 5, 10 => 6
  | 5, 34 => 1
  | 6, 8 => 1
  | 6, 10 => 6
  | 6, 22 => 1
  | 7, 11 => 1
  | 7, 21 => 1
  | 8, 10 => 6
  | 8, 22 => 1
  | 9, 11 => 1
  | 10, 10 => 6
  | 12, 4 => 1
  | 12, 8 => 1
  | 12, 16 => 6
  | 12, 22 => 1
  | 12, 30 => 1
  | 12, 34 => 6
  | _, _ => 0

def correct12B : Matrix (Coordinate 12) (Fin 6 × Fin 12) (ZMod 7) := fun i j ↦
  match coordinateIndex 12 i, equationIndex 12 j with
  | 0, 3 => 6
  | 0, 6 => 1
  | 0, 12 => 4
  | 0, 14 => 1
  | 0, 18 => 3
  | 0, 20 => 6
  | 0, 26 => 6
  | 0, 29 => 1
  | 0, 32 => 3
  | 0, 33 => 4
  | 0, 36 => 6
  | 0, 42 => 1
  | 0, 48 => 1
  | 0, 51 => 6
  | 1, 0 => 1
  | 1, 3 => 1
  | 1, 9 => 1
  | 1, 12 => 3
  | 1, 14 => 6
  | 1, 29 => 6
  | 1, 33 => 3
  | 1, 36 => 1
  | 1, 51 => 1
  | 2, 6 => 6
  | 2, 9 => 6
  | 2, 18 => 4
  | 2, 20 => 1
  | 2, 26 => 1
  | 2, 32 => 4
  | 2, 42 => 6
  | 2, 48 => 6
  | 3, 3 => 1
  | 3, 9 => 1
  | 3, 29 => 6
  | 3, 33 => 3
  | 3, 51 => 1
  | 5, 9 => 6
  | 5, 29 => 1
  | 5, 33 => 4
  | 5, 51 => 6
  | 6, 9 => 6
  | 6, 18 => 4
  | 6, 20 => 1
  | 6, 42 => 6
  | 7, 6 => 1
  | 7, 9 => 1
  | 7, 18 => 3
  | 7, 20 => 6
  | 7, 42 => 1
  | 9, 9 => 1
  | 12, 12 => 4
  | 13, 13 => 1
  | 14, 14 => 1
  | 17, 17 => 4
  | 18, 18 => 4
  | 19, 19 => 1
  | 20, 20 => 1
  | 23, 23 => 4
  | 24, 24 => 1
  | 25, 25 => 4
  | 26, 26 => 1
  | 27, 27 => 1
  | 28, 28 => 4
  | 29, 29 => 1
  | 32, 32 => 4
  | 33, 33 => 4
  | _, _ => 0

end

end Submission.Section7LowIndexCertificates

/- The row computations and assembly live in the split `Rows`/`Proof`
modules so each kernel reduction remains small. -/

/-
private theorem model12B_row_0_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (0, 0) j = delta (0, 0) j := by
  revert j
  decide +kernel

private theorem model12B_row_0_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (0, 1) j = delta (0, 1) j := by
  revert j
  decide +kernel

private theorem model12B_row_0_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (0, 2) j = delta (0, 2) j := by
  revert j
  decide +kernel

private theorem model12B_row_0_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (0, 3) j = delta (0, 3) j := by
  revert j
  decide +kernel

private theorem model12B_row_0_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (0, 4) j = delta (0, 4) j := by
  revert j
  decide +kernel

private theorem model12B_row_0_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (0, 5) j = delta (0, 5) j := by
  revert j
  decide +kernel

private theorem model12B_row_0_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (0, 6) j = delta (0, 6) j := by
  revert j
  decide +kernel

private theorem model12B_row_0_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (0, 7) j = delta (0, 7) j := by
  revert j
  decide +kernel

private theorem model12B_row_0_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (0, 8) j = delta (0, 8) j := by
  revert j
  decide +kernel

private theorem model12B_row_0_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (0, 9) j = delta (0, 9) j := by
  revert j
  decide +kernel

private theorem model12B_row_0_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (0, 10) j = delta (0, 10) j := by
  revert j
  decide +kernel

private theorem model12B_row_0_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (0, 11) j = delta (0, 11) j := by
  revert j
  decide +kernel

private theorem model12B_row_1_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (1, 0) j = delta (1, 0) j := by
  revert j
  decide +kernel

private theorem model12B_row_1_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (1, 1) j = delta (1, 1) j := by
  revert j
  decide +kernel

private theorem model12B_row_1_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (1, 2) j = delta (1, 2) j := by
  revert j
  decide +kernel

private theorem model12B_row_1_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (1, 3) j = delta (1, 3) j := by
  revert j
  decide +kernel

private theorem model12B_row_1_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (1, 4) j = delta (1, 4) j := by
  revert j
  decide +kernel

private theorem model12B_row_1_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (1, 5) j = delta (1, 5) j := by
  revert j
  decide +kernel

private theorem model12B_row_1_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (1, 6) j = delta (1, 6) j := by
  revert j
  decide +kernel

private theorem model12B_row_1_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (1, 7) j = delta (1, 7) j := by
  revert j
  decide +kernel

private theorem model12B_row_1_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (1, 8) j = delta (1, 8) j := by
  revert j
  decide +kernel

private theorem model12B_row_1_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (1, 9) j = delta (1, 9) j := by
  revert j
  decide +kernel

private theorem model12B_row_1_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (1, 10) j = delta (1, 10) j := by
  revert j
  decide +kernel

private theorem model12B_row_1_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (1, 11) j = delta (1, 11) j := by
  revert j
  decide +kernel

private theorem model12B_row_2_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (2, 0) j = delta (2, 0) j := by
  revert j
  decide +kernel

private theorem model12B_row_2_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (2, 1) j = delta (2, 1) j := by
  revert j
  decide +kernel

private theorem model12B_row_2_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (2, 2) j = delta (2, 2) j := by
  revert j
  decide +kernel

private theorem model12B_row_2_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (2, 3) j = delta (2, 3) j := by
  revert j
  decide +kernel

private theorem model12B_row_2_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (2, 4) j = delta (2, 4) j := by
  revert j
  decide +kernel

private theorem model12B_row_2_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (2, 5) j = delta (2, 5) j := by
  revert j
  decide +kernel

private theorem model12B_row_2_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (2, 6) j = delta (2, 6) j := by
  revert j
  decide +kernel

private theorem model12B_row_2_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (2, 7) j = delta (2, 7) j := by
  revert j
  decide +kernel

private theorem model12B_row_2_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (2, 8) j = delta (2, 8) j := by
  revert j
  decide +kernel

private theorem model12B_row_2_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (2, 9) j = delta (2, 9) j := by
  revert j
  decide +kernel

private theorem model12B_row_2_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (2, 10) j = delta (2, 10) j := by
  revert j
  decide +kernel

private theorem model12B_row_2_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12B residual12B extract12B correct12B
      (2, 11) j = delta (2, 11) j := by
  revert j
  decide +kernel

private theorem table12B_cocycleCertificate :
    HasCocycleCertificate 7 permutation12B residual12B := by
  refine ⟨extract12B, correct12B, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model12B_row_0_0 j
    · exact model12B_row_0_1 j
    · exact model12B_row_0_2 j
    · exact model12B_row_0_3 j
    · exact model12B_row_0_4 j
    · exact model12B_row_0_5 j
    · exact model12B_row_0_6 j
    · exact model12B_row_0_7 j
    · exact model12B_row_0_8 j
    · exact model12B_row_0_9 j
    · exact model12B_row_0_10 j
    · exact model12B_row_0_11 j
  · fin_cases i
    · exact model12B_row_1_0 j
    · exact model12B_row_1_1 j
    · exact model12B_row_1_2 j
    · exact model12B_row_1_3 j
    · exact model12B_row_1_4 j
    · exact model12B_row_1_5 j
    · exact model12B_row_1_6 j
    · exact model12B_row_1_7 j
    · exact model12B_row_1_8 j
    · exact model12B_row_1_9 j
    · exact model12B_row_1_10 j
    · exact model12B_row_1_11 j
  · fin_cases i
    · exact model12B_row_2_0 j
    · exact model12B_row_2_1 j
    · exact model12B_row_2_2 j
    · exact model12B_row_2_3 j
    · exact model12B_row_2_4 j
    · exact model12B_row_2_5 j
    · exact model12B_row_2_6 j
    · exact model12B_row_2_7 j
    · exact model12B_row_2_8 j
    · exact model12B_row_2_9 j
    · exact model12B_row_2_10 j
    · exact model12B_row_2_11 j

theorem model12B_cocycleCertificate :
    HasCocycleCertificate 7
      (generatorPermutation model12B.x model12B.y model12B.z) residual12B := by
  rw [← permutation12B_eq_model]
  exact table12B_cocycleCertificate

end

end Submission.Section7LowIndexCertificates
-/
