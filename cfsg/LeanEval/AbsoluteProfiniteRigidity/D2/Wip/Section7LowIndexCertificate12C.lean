module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 12C. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward12C (g : Generator) (i : Fin 12) : Fin 12 :=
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
  | 2, 2 => 9
  | 2, 3 => 0
  | 2, 4 => 11
  | 2, 5 => 7
  | 2, 6 => 1
  | 2, 7 => 5
  | 2, 8 => 10
  | 2, 9 => 2
  | 2, 10 => 8
  | 2, 11 => 4
  | _, _ => i

def backward12C (g : Generator) (i : Fin 12) : Fin 12 :=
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
  | 2, 2 => 9
  | 2, 3 => 0
  | 2, 4 => 11
  | 2, 5 => 7
  | 2, 6 => 1
  | 2, 7 => 5
  | 2, 8 => 10
  | 2, 9 => 2
  | 2, 10 => 8
  | 2, 11 => 4
  | _, _ => i

def tablePermutation12C (g : Generator) : Equiv.Perm (Fin 12) where
  toFun := forward12C g
  invFun := backward12C g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation12C : Generator → Equiv.Perm (Fin 12) :=
  tablePermutation12C

theorem permutation12C_eq_model :
    permutation12C = generatorPermutation model12C.x model12C.y model12C.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

def residual12C : Coordinate 12 → ZMod 7 := fun i ↦
  match coordinateIndex 12 i with
  | _ => 0

def extract12C : Matrix (Parameter 12) (Coordinate 12) (ZMod 7) := fun i j ↦
  match parameterIndex 12 i, coordinateIndex 12 j with
  | 0, 5 => 1
  | 0, 7 => 6
  | 0, 10 => 6
  | 0, 27 => 1
  | 0, 31 => 1
  | 0, 34 => 1
  | 1, 8 => 1
  | 1, 10 => 6
  | 1, 30 => 1
  | 1, 34 => 1
  | 2, 11 => 1
  | 2, 33 => 1
  | 3, 5 => 1
  | 3, 7 => 6
  | 3, 10 => 6
  | 3, 31 => 1
  | 3, 34 => 1
  | 4, 35 => 1
  | 5, 7 => 6
  | 5, 10 => 6
  | 5, 31 => 1
  | 5, 34 => 1
  | 6, 8 => 1
  | 6, 10 => 6
  | 6, 34 => 1
  | 7, 7 => 6
  | 7, 10 => 6
  | 7, 34 => 1
  | 8, 10 => 6
  | 8, 34 => 1
  | 9, 11 => 1
  | 10, 10 => 6
  | _, _ => 0

def correct12C : Matrix (Coordinate 12) (Fin 6 × Fin 12) (ZMod 7) := fun i j ↦
  match coordinateIndex 12 i, equationIndex 12 j with
  | 0, 6 => 6
  | 0, 24 => 1
  | 0, 29 => 1
  | 0, 49 => 6
  | 1, 9 => 6
  | 1, 25 => 1
  | 1, 32 => 1
  | 1, 50 => 6
  | 2, 0 => 1
  | 2, 6 => 1
  | 2, 9 => 1
  | 2, 24 => 6
  | 2, 25 => 6
  | 2, 29 => 6
  | 2, 32 => 6
  | 2, 49 => 1
  | 2, 50 => 1
  | 3, 0 => 6
  | 3, 6 => 6
  | 3, 9 => 6
  | 3, 24 => 1
  | 3, 25 => 1
  | 3, 26 => 1
  | 3, 29 => 1
  | 3, 32 => 1
  | 3, 48 => 6
  | 3, 49 => 6
  | 3, 50 => 6
  | 4, 0 => 1
  | 4, 3 => 1
  | 4, 6 => 1
  | 4, 9 => 1
  | 4, 24 => 6
  | 4, 25 => 6
  | 4, 26 => 6
  | 4, 29 => 6
  | 4, 32 => 6
  | 4, 48 => 1
  | 4, 49 => 1
  | 4, 50 => 1
  | 6, 6 => 1
  | 9, 9 => 1
  | 12, 12 => 1
  | 12, 24 => 1
  | 12, 60 => 2
  | 13, 13 => 1
  | 13, 25 => 1
  | 13, 61 => 2
  | 14, 14 => 1
  | 14, 26 => 1
  | 14, 62 => 2
  | 15, 24 => 6
  | 15, 60 => 5
  | 16, 14 => 1
  | 16, 16 => 1
  | 16, 24 => 6
  | 16, 36 => 6
  | 16, 48 => 1
  | 16, 60 => 5
  | 16, 62 => 2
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
  | 20, 13 => 6
  | 20, 26 => 1
  | 20, 32 => 1
  | 20, 38 => 1
  | 20, 50 => 6
  | 20, 61 => 5
  | 20, 62 => 2
  | 21, 26 => 6
  | 21, 62 => 5
  | 22, 13 => 1
  | 22, 20 => 1
  | 22, 26 => 6
  | 22, 32 => 6
  | 22, 38 => 6
  | 22, 50 => 1
  | 22, 61 => 2
  | 22, 62 => 5
  | 23, 14 => 6
  | 23, 24 => 1
  | 23, 36 => 1
  | 23, 48 => 6
  | 23, 60 => 2
  | 23, 62 => 5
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
private theorem model12C_row_0_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (0, 0) j = delta (0, 0) j := by
  revert j
  decide +kernel

private theorem model12C_row_0_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (0, 1) j = delta (0, 1) j := by
  revert j
  decide +kernel

private theorem model12C_row_0_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (0, 2) j = delta (0, 2) j := by
  revert j
  decide +kernel

private theorem model12C_row_0_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (0, 3) j = delta (0, 3) j := by
  revert j
  decide +kernel

private theorem model12C_row_0_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (0, 4) j = delta (0, 4) j := by
  revert j
  decide +kernel

private theorem model12C_row_0_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (0, 5) j = delta (0, 5) j := by
  revert j
  decide +kernel

private theorem model12C_row_0_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (0, 6) j = delta (0, 6) j := by
  revert j
  decide +kernel

private theorem model12C_row_0_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (0, 7) j = delta (0, 7) j := by
  revert j
  decide +kernel

private theorem model12C_row_0_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (0, 8) j = delta (0, 8) j := by
  revert j
  decide +kernel

private theorem model12C_row_0_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (0, 9) j = delta (0, 9) j := by
  revert j
  decide +kernel

private theorem model12C_row_0_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (0, 10) j = delta (0, 10) j := by
  revert j
  decide +kernel

private theorem model12C_row_0_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (0, 11) j = delta (0, 11) j := by
  revert j
  decide +kernel

private theorem model12C_row_1_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (1, 0) j = delta (1, 0) j := by
  revert j
  decide +kernel

private theorem model12C_row_1_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (1, 1) j = delta (1, 1) j := by
  revert j
  decide +kernel

private theorem model12C_row_1_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (1, 2) j = delta (1, 2) j := by
  revert j
  decide +kernel

private theorem model12C_row_1_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (1, 3) j = delta (1, 3) j := by
  revert j
  decide +kernel

private theorem model12C_row_1_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (1, 4) j = delta (1, 4) j := by
  revert j
  decide +kernel

private theorem model12C_row_1_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (1, 5) j = delta (1, 5) j := by
  revert j
  decide +kernel

private theorem model12C_row_1_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (1, 6) j = delta (1, 6) j := by
  revert j
  decide +kernel

private theorem model12C_row_1_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (1, 7) j = delta (1, 7) j := by
  revert j
  decide +kernel

private theorem model12C_row_1_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (1, 8) j = delta (1, 8) j := by
  revert j
  decide +kernel

private theorem model12C_row_1_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (1, 9) j = delta (1, 9) j := by
  revert j
  decide +kernel

private theorem model12C_row_1_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (1, 10) j = delta (1, 10) j := by
  revert j
  decide +kernel

private theorem model12C_row_1_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (1, 11) j = delta (1, 11) j := by
  revert j
  decide +kernel

private theorem model12C_row_2_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (2, 0) j = delta (2, 0) j := by
  revert j
  decide +kernel

private theorem model12C_row_2_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (2, 1) j = delta (2, 1) j := by
  revert j
  decide +kernel

private theorem model12C_row_2_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (2, 2) j = delta (2, 2) j := by
  revert j
  decide +kernel

private theorem model12C_row_2_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (2, 3) j = delta (2, 3) j := by
  revert j
  decide +kernel

private theorem model12C_row_2_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (2, 4) j = delta (2, 4) j := by
  revert j
  decide +kernel

private theorem model12C_row_2_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (2, 5) j = delta (2, 5) j := by
  revert j
  decide +kernel

private theorem model12C_row_2_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (2, 6) j = delta (2, 6) j := by
  revert j
  decide +kernel

private theorem model12C_row_2_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (2, 7) j = delta (2, 7) j := by
  revert j
  decide +kernel

private theorem model12C_row_2_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (2, 8) j = delta (2, 8) j := by
  revert j
  decide +kernel

private theorem model12C_row_2_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (2, 9) j = delta (2, 9) j := by
  revert j
  decide +kernel

private theorem model12C_row_2_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (2, 10) j = delta (2, 10) j := by
  revert j
  decide +kernel

private theorem model12C_row_2_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12C residual12C extract12C correct12C
      (2, 11) j = delta (2, 11) j := by
  revert j
  decide +kernel

private theorem table12C_cocycleCertificate :
    HasCocycleCertificate 7 permutation12C residual12C := by
  refine ⟨extract12C, correct12C, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model12C_row_0_0 j
    · exact model12C_row_0_1 j
    · exact model12C_row_0_2 j
    · exact model12C_row_0_3 j
    · exact model12C_row_0_4 j
    · exact model12C_row_0_5 j
    · exact model12C_row_0_6 j
    · exact model12C_row_0_7 j
    · exact model12C_row_0_8 j
    · exact model12C_row_0_9 j
    · exact model12C_row_0_10 j
    · exact model12C_row_0_11 j
  · fin_cases i
    · exact model12C_row_1_0 j
    · exact model12C_row_1_1 j
    · exact model12C_row_1_2 j
    · exact model12C_row_1_3 j
    · exact model12C_row_1_4 j
    · exact model12C_row_1_5 j
    · exact model12C_row_1_6 j
    · exact model12C_row_1_7 j
    · exact model12C_row_1_8 j
    · exact model12C_row_1_9 j
    · exact model12C_row_1_10 j
    · exact model12C_row_1_11 j
  · fin_cases i
    · exact model12C_row_2_0 j
    · exact model12C_row_2_1 j
    · exact model12C_row_2_2 j
    · exact model12C_row_2_3 j
    · exact model12C_row_2_4 j
    · exact model12C_row_2_5 j
    · exact model12C_row_2_6 j
    · exact model12C_row_2_7 j
    · exact model12C_row_2_8 j
    · exact model12C_row_2_9 j
    · exact model12C_row_2_10 j
    · exact model12C_row_2_11 j

theorem model12C_cocycleCertificate :
    HasCocycleCertificate 7
      (generatorPermutation model12C.x model12C.y model12C.z) residual12C := by
  rw [← permutation12C_eq_model]
  exact table12C_cocycleCertificate

end

end Submission.Section7LowIndexCertificates
-/
