module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 12F. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward12F (g : Generator) (i : Fin 12) : Fin 12 :=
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
  | 2, 0 => 4
  | 2, 1 => 9
  | 2, 2 => 7
  | 2, 3 => 10
  | 2, 4 => 0
  | 2, 5 => 6
  | 2, 6 => 5
  | 2, 7 => 2
  | 2, 8 => 11
  | 2, 9 => 1
  | 2, 10 => 3
  | 2, 11 => 8
  | _, _ => i

def backward12F (g : Generator) (i : Fin 12) : Fin 12 :=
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
  | 2, 0 => 4
  | 2, 1 => 9
  | 2, 2 => 7
  | 2, 3 => 10
  | 2, 4 => 0
  | 2, 5 => 6
  | 2, 6 => 5
  | 2, 7 => 2
  | 2, 8 => 11
  | 2, 9 => 1
  | 2, 10 => 3
  | 2, 11 => 8
  | _, _ => i

def tablePermutation12F (g : Generator) : Equiv.Perm (Fin 12) where
  toFun := forward12F g
  invFun := backward12F g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation12F : Generator → Equiv.Perm (Fin 12) :=
  tablePermutation12F

theorem permutation12F_eq_model :
    permutation12F = generatorPermutation model12F.x model12F.y model12F.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

def residual12F : Coordinate 12 → ZMod 7 := fun i ↦
  match coordinateIndex 12 i with
  | 1 => 1
  | 2 => 6
  | 3 => 1
  | 5 => 6
  | 6 => 1
  | 7 => 6
  | 9 => 6
  | 10 => 1
  | _ => 0

def extract12F : Matrix (Parameter 12) (Coordinate 12) (ZMod 7) := fun i j ↦
  match parameterIndex 12 i, coordinateIndex 12 j with
  | 0, 23 => 1
  | 0, 28 => 1
  | 1, 11 => 1
  | 1, 33 => 1
  | 2, 11 => 1
  | 2, 21 => 1
  | 3, 22 => 6
  | 3, 34 => 1
  | 3, 35 => 1
  | 4, 23 => 1
  | 5, 11 => 1
  | 5, 19 => 1
  | 5, 21 => 1
  | 5, 31 => 6
  | 6, 11 => 1
  | 6, 19 => 1
  | 6, 21 => 1
  | 6, 30 => 6
  | 6, 31 => 6
  | 7, 11 => 1
  | 7, 21 => 1
  | 7, 31 => 6
  | 8, 35 => 1
  | 9, 11 => 1
  | 10, 22 => 6
  | 10, 35 => 1
  | 12, 10 => 1
  | 12, 22 => 6
  | 12, 35 => 1
  | _, _ => 0

def correct12F : Matrix (Coordinate 12) (Fin 6 × Fin 12) (ZMod 7) := fun i j ↦
  match coordinateIndex 12 i, equationIndex 12 j with
  | 0, 0 => 5
  | 0, 3 => 3
  | 0, 6 => 6
  | 0, 12 => 4
  | 0, 13 => 1
  | 0, 14 => 5
  | 0, 16 => 6
  | 0, 17 => 4
  | 0, 24 => 5
  | 0, 25 => 5
  | 0, 26 => 1
  | 0, 27 => 6
  | 0, 29 => 4
  | 0, 36 => 2
  | 0, 37 => 3
  | 0, 38 => 6
  | 0, 48 => 3
  | 0, 49 => 1
  | 0, 50 => 6
  | 0, 60 => 1
  | 0, 61 => 3
  | 1, 0 => 5
  | 1, 3 => 1
  | 1, 6 => 2
  | 1, 9 => 6
  | 1, 12 => 6
  | 1, 13 => 5
  | 1, 14 => 3
  | 1, 16 => 3
  | 1, 17 => 6
  | 1, 20 => 1
  | 1, 24 => 6
  | 1, 25 => 4
  | 1, 26 => 5
  | 1, 27 => 3
  | 1, 29 => 6
  | 1, 36 => 4
  | 1, 37 => 1
  | 1, 38 => 2
  | 1, 48 => 1
  | 1, 49 => 4
  | 1, 50 => 2
  | 1, 60 => 4
  | 1, 61 => 1
  | 2, 0 => 5
  | 2, 3 => 3
  | 2, 6 => 6
  | 2, 9 => 1
  | 2, 12 => 4
  | 2, 13 => 1
  | 2, 14 => 6
  | 2, 16 => 5
  | 2, 17 => 4
  | 2, 20 => 6
  | 2, 24 => 3
  | 2, 25 => 5
  | 2, 26 => 1
  | 2, 27 => 5
  | 2, 29 => 4
  | 2, 36 => 1
  | 2, 37 => 3
  | 2, 38 => 6
  | 2, 48 => 3
  | 2, 49 => 2
  | 2, 50 => 6
  | 2, 60 => 2
  | 2, 61 => 3
  | 3, 0 => 2
  | 3, 3 => 4
  | 3, 6 => 1
  | 3, 9 => 6
  | 3, 12 => 3
  | 3, 13 => 6
  | 3, 14 => 2
  | 3, 16 => 1
  | 3, 17 => 3
  | 3, 24 => 3
  | 3, 25 => 2
  | 3, 26 => 6
  | 3, 27 => 2
  | 3, 29 => 3
  | 3, 36 => 5
  | 3, 37 => 4
  | 3, 38 => 1
  | 3, 48 => 4
  | 3, 49 => 5
  | 3, 50 => 1
  | 3, 60 => 6
  | 3, 61 => 4
  | 4, 0 => 6
  | 4, 3 => 2
  | 4, 6 => 3
  | 4, 12 => 5
  | 4, 13 => 4
  | 4, 14 => 2
  | 4, 16 => 3
  | 4, 17 => 5
  | 4, 24 => 6
  | 4, 25 => 3
  | 4, 26 => 5
  | 4, 27 => 3
  | 4, 29 => 6
  | 4, 36 => 5
  | 4, 37 => 2
  | 4, 38 => 3
  | 4, 48 => 1
  | 4, 49 => 4
  | 4, 50 => 3
  | 4, 60 => 4
  | 4, 61 => 1
  | 5, 0 => 6
  | 5, 3 => 2
  | 5, 6 => 3
  | 5, 9 => 1
  | 5, 12 => 6
  | 5, 13 => 4
  | 5, 14 => 3
  | 5, 16 => 3
  | 5, 17 => 6
  | 5, 24 => 5
  | 5, 25 => 2
  | 5, 26 => 3
  | 5, 27 => 2
  | 5, 29 => 5
  | 5, 36 => 4
  | 5, 37 => 1
  | 5, 38 => 3
  | 5, 48 => 2
  | 5, 49 => 5
  | 5, 50 => 3
  | 5, 60 => 4
  | 5, 61 => 2
  | 6, 0 => 3
  | 6, 3 => 2
  | 6, 6 => 5
  | 6, 9 => 6
  | 6, 12 => 5
  | 6, 13 => 2
  | 6, 14 => 6
  | 6, 16 => 6
  | 6, 17 => 5
  | 6, 20 => 1
  | 6, 24 => 5
  | 6, 25 => 6
  | 6, 26 => 2
  | 6, 27 => 6
  | 6, 29 => 4
  | 6, 36 => 1
  | 6, 37 => 2
  | 6, 38 => 5
  | 6, 48 => 2
  | 6, 49 => 1
  | 6, 50 => 5
  | 6, 60 => 1
  | 6, 61 => 3
  | 7, 0 => 2
  | 7, 3 => 6
  | 7, 6 => 5
  | 7, 9 => 1
  | 7, 12 => 1
  | 7, 13 => 2
  | 7, 14 => 4
  | 7, 16 => 4
  | 7, 17 => 1
  | 7, 20 => 6
  | 7, 24 => 1
  | 7, 25 => 4
  | 7, 26 => 2
  | 7, 27 => 4
  | 7, 29 => 1
  | 7, 36 => 3
  | 7, 37 => 6
  | 7, 38 => 5
  | 7, 48 => 6
  | 7, 49 => 3
  | 7, 50 => 4
  | 7, 60 => 3
  | 7, 61 => 6
  | 8, 0 => 2
  | 8, 3 => 6
  | 8, 6 => 5
  | 8, 12 => 1
  | 8, 13 => 3
  | 8, 14 => 4
  | 8, 16 => 4
  | 8, 17 => 1
  | 8, 24 => 1
  | 8, 25 => 4
  | 8, 26 => 3
  | 8, 27 => 4
  | 8, 29 => 2
  | 8, 36 => 3
  | 8, 37 => 6
  | 8, 38 => 4
  | 8, 48 => 6
  | 8, 49 => 3
  | 8, 50 => 5
  | 8, 60 => 3
  | 8, 61 => 5
  | 9, 9 => 1
  | 12, 12 => 1
  | 12, 16 => 1
  | 12, 20 => 1
  | 12, 24 => 1
  | 12, 60 => 6
  | 13, 13 => 1
  | 13, 25 => 1
  | 13, 26 => 1
  | 13, 29 => 1
  | 13, 61 => 6
  | 14, 14 => 1
  | 15, 16 => 6
  | 15, 20 => 6
  | 15, 24 => 6
  | 15, 60 => 1
  | 16, 16 => 1
  | 17, 17 => 1
  | 18, 25 => 6
  | 18, 26 => 6
  | 18, 29 => 6
  | 18, 61 => 1
  | 20, 20 => 1
  | 24, 24 => 1
  | 25, 25 => 1
  | 26, 26 => 1
  | 27, 27 => 1
  | 29, 29 => 1
  | 32, 32 => 1
  | _, _ => 0

end

end Submission.Section7LowIndexCertificates

/- The row computations and assembly live in the split `Rows`/`Proof`
modules so each kernel reduction remains small. -/

/-
private theorem model12F_row_0_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (0, 0) j = delta (0, 0) j := by
  revert j
  decide +kernel

private theorem model12F_row_0_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (0, 1) j = delta (0, 1) j := by
  revert j
  decide +kernel

private theorem model12F_row_0_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (0, 2) j = delta (0, 2) j := by
  revert j
  decide +kernel

private theorem model12F_row_0_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (0, 3) j = delta (0, 3) j := by
  revert j
  decide +kernel

private theorem model12F_row_0_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (0, 4) j = delta (0, 4) j := by
  revert j
  decide +kernel

private theorem model12F_row_0_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (0, 5) j = delta (0, 5) j := by
  revert j
  decide +kernel

private theorem model12F_row_0_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (0, 6) j = delta (0, 6) j := by
  revert j
  decide +kernel

private theorem model12F_row_0_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (0, 7) j = delta (0, 7) j := by
  revert j
  decide +kernel

private theorem model12F_row_0_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (0, 8) j = delta (0, 8) j := by
  revert j
  decide +kernel

private theorem model12F_row_0_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (0, 9) j = delta (0, 9) j := by
  revert j
  decide +kernel

private theorem model12F_row_0_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (0, 10) j = delta (0, 10) j := by
  revert j
  decide +kernel

private theorem model12F_row_0_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (0, 11) j = delta (0, 11) j := by
  revert j
  decide +kernel

private theorem model12F_row_1_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (1, 0) j = delta (1, 0) j := by
  revert j
  decide +kernel

private theorem model12F_row_1_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (1, 1) j = delta (1, 1) j := by
  revert j
  decide +kernel

private theorem model12F_row_1_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (1, 2) j = delta (1, 2) j := by
  revert j
  decide +kernel

private theorem model12F_row_1_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (1, 3) j = delta (1, 3) j := by
  revert j
  decide +kernel

private theorem model12F_row_1_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (1, 4) j = delta (1, 4) j := by
  revert j
  decide +kernel

private theorem model12F_row_1_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (1, 5) j = delta (1, 5) j := by
  revert j
  decide +kernel

private theorem model12F_row_1_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (1, 6) j = delta (1, 6) j := by
  revert j
  decide +kernel

private theorem model12F_row_1_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (1, 7) j = delta (1, 7) j := by
  revert j
  decide +kernel

private theorem model12F_row_1_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (1, 8) j = delta (1, 8) j := by
  revert j
  decide +kernel

private theorem model12F_row_1_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (1, 9) j = delta (1, 9) j := by
  revert j
  decide +kernel

private theorem model12F_row_1_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (1, 10) j = delta (1, 10) j := by
  revert j
  decide +kernel

private theorem model12F_row_1_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (1, 11) j = delta (1, 11) j := by
  revert j
  decide +kernel

private theorem model12F_row_2_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (2, 0) j = delta (2, 0) j := by
  revert j
  decide +kernel

private theorem model12F_row_2_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (2, 1) j = delta (2, 1) j := by
  revert j
  decide +kernel

private theorem model12F_row_2_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (2, 2) j = delta (2, 2) j := by
  revert j
  decide +kernel

private theorem model12F_row_2_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (2, 3) j = delta (2, 3) j := by
  revert j
  decide +kernel

private theorem model12F_row_2_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (2, 4) j = delta (2, 4) j := by
  revert j
  decide +kernel

private theorem model12F_row_2_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (2, 5) j = delta (2, 5) j := by
  revert j
  decide +kernel

private theorem model12F_row_2_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (2, 6) j = delta (2, 6) j := by
  revert j
  decide +kernel

private theorem model12F_row_2_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (2, 7) j = delta (2, 7) j := by
  revert j
  decide +kernel

private theorem model12F_row_2_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (2, 8) j = delta (2, 8) j := by
  revert j
  decide +kernel

private theorem model12F_row_2_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (2, 9) j = delta (2, 9) j := by
  revert j
  decide +kernel

private theorem model12F_row_2_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (2, 10) j = delta (2, 10) j := by
  revert j
  decide +kernel

private theorem model12F_row_2_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12F residual12F extract12F correct12F
      (2, 11) j = delta (2, 11) j := by
  revert j
  decide +kernel

private theorem table12F_cocycleCertificate :
    HasCocycleCertificate 7 permutation12F residual12F := by
  refine ⟨extract12F, correct12F, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model12F_row_0_0 j
    · exact model12F_row_0_1 j
    · exact model12F_row_0_2 j
    · exact model12F_row_0_3 j
    · exact model12F_row_0_4 j
    · exact model12F_row_0_5 j
    · exact model12F_row_0_6 j
    · exact model12F_row_0_7 j
    · exact model12F_row_0_8 j
    · exact model12F_row_0_9 j
    · exact model12F_row_0_10 j
    · exact model12F_row_0_11 j
  · fin_cases i
    · exact model12F_row_1_0 j
    · exact model12F_row_1_1 j
    · exact model12F_row_1_2 j
    · exact model12F_row_1_3 j
    · exact model12F_row_1_4 j
    · exact model12F_row_1_5 j
    · exact model12F_row_1_6 j
    · exact model12F_row_1_7 j
    · exact model12F_row_1_8 j
    · exact model12F_row_1_9 j
    · exact model12F_row_1_10 j
    · exact model12F_row_1_11 j
  · fin_cases i
    · exact model12F_row_2_0 j
    · exact model12F_row_2_1 j
    · exact model12F_row_2_2 j
    · exact model12F_row_2_3 j
    · exact model12F_row_2_4 j
    · exact model12F_row_2_5 j
    · exact model12F_row_2_6 j
    · exact model12F_row_2_7 j
    · exact model12F_row_2_8 j
    · exact model12F_row_2_9 j
    · exact model12F_row_2_10 j
    · exact model12F_row_2_11 j

theorem model12F_cocycleCertificate :
    HasCocycleCertificate 7
      (generatorPermutation model12F.x model12F.y model12F.z) residual12F := by
  rw [← permutation12F_eq_model]
  exact table12F_cocycleCertificate

end

end Submission.Section7LowIndexCertificates
-/
