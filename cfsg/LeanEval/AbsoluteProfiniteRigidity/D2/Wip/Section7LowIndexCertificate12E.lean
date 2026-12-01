module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 12E. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward12E (g : Generator) (i : Fin 12) : Fin 12 :=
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
  | 2, 2 => 11
  | 2, 3 => 0
  | 2, 4 => 10
  | 2, 5 => 7
  | 2, 6 => 1
  | 2, 7 => 5
  | 2, 8 => 9
  | 2, 9 => 8
  | 2, 10 => 4
  | 2, 11 => 2
  | _, _ => i

def backward12E (g : Generator) (i : Fin 12) : Fin 12 :=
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
  | 2, 2 => 11
  | 2, 3 => 0
  | 2, 4 => 10
  | 2, 5 => 7
  | 2, 6 => 1
  | 2, 7 => 5
  | 2, 8 => 9
  | 2, 9 => 8
  | 2, 10 => 4
  | 2, 11 => 2
  | _, _ => i

def tablePermutation12E (g : Generator) : Equiv.Perm (Fin 12) where
  toFun := forward12E g
  invFun := backward12E g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation12E : Generator → Equiv.Perm (Fin 12) :=
  tablePermutation12E

theorem permutation12E_eq_model :
    permutation12E = generatorPermutation model12E.x model12E.y model12E.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

def residual12E : Coordinate 12 → ZMod 7 := fun i ↦
  match coordinateIndex 12 i with
  | _ => 0

def extract12E : Matrix (Parameter 12) (Coordinate 12) (ZMod 7) := fun i j ↦
  match parameterIndex 12 i, coordinateIndex 12 j with
  | 0, 5 => 1
  | 0, 7 => 6
  | 0, 22 => 1
  | 0, 23 => 1
  | 0, 27 => 1
  | 0, 31 => 1
  | 0, 34 => 6
  | 1, 8 => 1
  | 1, 22 => 1
  | 1, 23 => 1
  | 1, 30 => 1
  | 1, 34 => 6
  | 2, 35 => 1
  | 3, 5 => 1
  | 3, 7 => 6
  | 3, 22 => 1
  | 3, 23 => 1
  | 3, 31 => 1
  | 3, 34 => 6
  | 4, 23 => 1
  | 5, 7 => 6
  | 5, 22 => 1
  | 5, 23 => 1
  | 5, 31 => 1
  | 5, 34 => 6
  | 6, 8 => 1
  | 6, 22 => 1
  | 6, 23 => 1
  | 6, 34 => 6
  | 7, 7 => 6
  | 7, 22 => 1
  | 7, 23 => 1
  | 7, 34 => 6
  | 8, 22 => 1
  | 8, 23 => 1
  | 8, 34 => 6
  | 9, 22 => 1
  | 9, 23 => 1
  | 9, 33 => 6
  | 9, 34 => 6
  | 10, 23 => 1
  | 10, 34 => 6
  | _, _ => 0

def correct12E : Matrix (Coordinate 12) (Fin 6 × Fin 12) (ZMod 7) := fun i j ↦
  match coordinateIndex 12 i, equationIndex 12 j with
  | 0, 6 => 6
  | 0, 24 => 1
  | 0, 29 => 1
  | 0, 49 => 6
  | 1, 9 => 2
  | 1, 13 => 5
  | 1, 14 => 2
  | 1, 20 => 5
  | 1, 24 => 5
  | 1, 25 => 1
  | 1, 26 => 2
  | 1, 28 => 4
  | 1, 36 => 5
  | 1, 38 => 2
  | 1, 48 => 2
  | 1, 50 => 4
  | 1, 60 => 3
  | 1, 61 => 3
  | 1, 62 => 3
  | 2, 0 => 1
  | 2, 6 => 1
  | 2, 9 => 5
  | 2, 13 => 2
  | 2, 14 => 5
  | 2, 20 => 2
  | 2, 24 => 1
  | 2, 25 => 6
  | 2, 26 => 5
  | 2, 28 => 3
  | 2, 29 => 6
  | 2, 36 => 2
  | 2, 38 => 5
  | 2, 48 => 5
  | 2, 49 => 1
  | 2, 50 => 3
  | 2, 60 => 4
  | 2, 61 => 4
  | 2, 62 => 4
  | 3, 0 => 6
  | 3, 6 => 6
  | 3, 9 => 4
  | 3, 13 => 3
  | 3, 14 => 5
  | 3, 20 => 3
  | 3, 24 => 3
  | 3, 25 => 1
  | 3, 26 => 5
  | 3, 28 => 2
  | 3, 29 => 1
  | 3, 36 => 2
  | 3, 38 => 4
  | 3, 48 => 4
  | 3, 49 => 6
  | 3, 50 => 2
  | 3, 60 => 4
  | 3, 61 => 6
  | 3, 62 => 5
  | 4, 0 => 1
  | 4, 3 => 1
  | 4, 6 => 1
  | 4, 9 => 3
  | 4, 13 => 4
  | 4, 14 => 2
  | 4, 20 => 4
  | 4, 24 => 4
  | 4, 25 => 6
  | 4, 26 => 2
  | 4, 28 => 5
  | 4, 29 => 6
  | 4, 36 => 5
  | 4, 38 => 3
  | 4, 48 => 3
  | 4, 49 => 1
  | 4, 50 => 5
  | 4, 60 => 3
  | 4, 61 => 1
  | 4, 62 => 2
  | 6, 6 => 1
  | 9, 9 => 5
  | 9, 13 => 3
  | 9, 14 => 5
  | 9, 20 => 3
  | 9, 24 => 2
  | 9, 26 => 4
  | 9, 28 => 2
  | 9, 32 => 6
  | 9, 36 => 2
  | 9, 38 => 4
  | 9, 48 => 5
  | 9, 50 => 3
  | 9, 60 => 4
  | 9, 61 => 6
  | 9, 62 => 5
  | 10, 9 => 5
  | 10, 13 => 2
  | 10, 14 => 4
  | 10, 20 => 2
  | 10, 24 => 3
  | 10, 26 => 5
  | 10, 28 => 2
  | 10, 36 => 3
  | 10, 38 => 5
  | 10, 48 => 4
  | 10, 50 => 2
  | 10, 60 => 6
  | 10, 61 => 4
  | 10, 62 => 5
  | 11, 9 => 5
  | 11, 13 => 2
  | 11, 14 => 5
  | 11, 20 => 2
  | 11, 24 => 2
  | 11, 26 => 5
  | 11, 28 => 3
  | 11, 32 => 1
  | 11, 36 => 2
  | 11, 38 => 5
  | 11, 48 => 5
  | 11, 50 => 2
  | 11, 60 => 4
  | 11, 61 => 4
  | 11, 62 => 4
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
private theorem model12E_row_0_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (0, 0) j = delta (0, 0) j := by
  revert j
  decide +kernel

private theorem model12E_row_0_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (0, 1) j = delta (0, 1) j := by
  revert j
  decide +kernel

private theorem model12E_row_0_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (0, 2) j = delta (0, 2) j := by
  revert j
  decide +kernel

private theorem model12E_row_0_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (0, 3) j = delta (0, 3) j := by
  revert j
  decide +kernel

private theorem model12E_row_0_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (0, 4) j = delta (0, 4) j := by
  revert j
  decide +kernel

private theorem model12E_row_0_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (0, 5) j = delta (0, 5) j := by
  revert j
  decide +kernel

private theorem model12E_row_0_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (0, 6) j = delta (0, 6) j := by
  revert j
  decide +kernel

private theorem model12E_row_0_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (0, 7) j = delta (0, 7) j := by
  revert j
  decide +kernel

private theorem model12E_row_0_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (0, 8) j = delta (0, 8) j := by
  revert j
  decide +kernel

private theorem model12E_row_0_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (0, 9) j = delta (0, 9) j := by
  revert j
  decide +kernel

private theorem model12E_row_0_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (0, 10) j = delta (0, 10) j := by
  revert j
  decide +kernel

private theorem model12E_row_0_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (0, 11) j = delta (0, 11) j := by
  revert j
  decide +kernel

private theorem model12E_row_1_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (1, 0) j = delta (1, 0) j := by
  revert j
  decide +kernel

private theorem model12E_row_1_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (1, 1) j = delta (1, 1) j := by
  revert j
  decide +kernel

private theorem model12E_row_1_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (1, 2) j = delta (1, 2) j := by
  revert j
  decide +kernel

private theorem model12E_row_1_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (1, 3) j = delta (1, 3) j := by
  revert j
  decide +kernel

private theorem model12E_row_1_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (1, 4) j = delta (1, 4) j := by
  revert j
  decide +kernel

private theorem model12E_row_1_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (1, 5) j = delta (1, 5) j := by
  revert j
  decide +kernel

private theorem model12E_row_1_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (1, 6) j = delta (1, 6) j := by
  revert j
  decide +kernel

private theorem model12E_row_1_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (1, 7) j = delta (1, 7) j := by
  revert j
  decide +kernel

private theorem model12E_row_1_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (1, 8) j = delta (1, 8) j := by
  revert j
  decide +kernel

private theorem model12E_row_1_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (1, 9) j = delta (1, 9) j := by
  revert j
  decide +kernel

private theorem model12E_row_1_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (1, 10) j = delta (1, 10) j := by
  revert j
  decide +kernel

private theorem model12E_row_1_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (1, 11) j = delta (1, 11) j := by
  revert j
  decide +kernel

private theorem model12E_row_2_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (2, 0) j = delta (2, 0) j := by
  revert j
  decide +kernel

private theorem model12E_row_2_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (2, 1) j = delta (2, 1) j := by
  revert j
  decide +kernel

private theorem model12E_row_2_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (2, 2) j = delta (2, 2) j := by
  revert j
  decide +kernel

private theorem model12E_row_2_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (2, 3) j = delta (2, 3) j := by
  revert j
  decide +kernel

private theorem model12E_row_2_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (2, 4) j = delta (2, 4) j := by
  revert j
  decide +kernel

private theorem model12E_row_2_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (2, 5) j = delta (2, 5) j := by
  revert j
  decide +kernel

private theorem model12E_row_2_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (2, 6) j = delta (2, 6) j := by
  revert j
  decide +kernel

private theorem model12E_row_2_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (2, 7) j = delta (2, 7) j := by
  revert j
  decide +kernel

private theorem model12E_row_2_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (2, 8) j = delta (2, 8) j := by
  revert j
  decide +kernel

private theorem model12E_row_2_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (2, 9) j = delta (2, 9) j := by
  revert j
  decide +kernel

private theorem model12E_row_2_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (2, 10) j = delta (2, 10) j := by
  revert j
  decide +kernel

private theorem model12E_row_2_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12E residual12E extract12E correct12E
      (2, 11) j = delta (2, 11) j := by
  revert j
  decide +kernel

private theorem table12E_cocycleCertificate :
    HasCocycleCertificate 7 permutation12E residual12E := by
  refine ⟨extract12E, correct12E, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model12E_row_0_0 j
    · exact model12E_row_0_1 j
    · exact model12E_row_0_2 j
    · exact model12E_row_0_3 j
    · exact model12E_row_0_4 j
    · exact model12E_row_0_5 j
    · exact model12E_row_0_6 j
    · exact model12E_row_0_7 j
    · exact model12E_row_0_8 j
    · exact model12E_row_0_9 j
    · exact model12E_row_0_10 j
    · exact model12E_row_0_11 j
  · fin_cases i
    · exact model12E_row_1_0 j
    · exact model12E_row_1_1 j
    · exact model12E_row_1_2 j
    · exact model12E_row_1_3 j
    · exact model12E_row_1_4 j
    · exact model12E_row_1_5 j
    · exact model12E_row_1_6 j
    · exact model12E_row_1_7 j
    · exact model12E_row_1_8 j
    · exact model12E_row_1_9 j
    · exact model12E_row_1_10 j
    · exact model12E_row_1_11 j
  · fin_cases i
    · exact model12E_row_2_0 j
    · exact model12E_row_2_1 j
    · exact model12E_row_2_2 j
    · exact model12E_row_2_3 j
    · exact model12E_row_2_4 j
    · exact model12E_row_2_5 j
    · exact model12E_row_2_6 j
    · exact model12E_row_2_7 j
    · exact model12E_row_2_8 j
    · exact model12E_row_2_9 j
    · exact model12E_row_2_10 j
    · exact model12E_row_2_11 j

theorem model12E_cocycleCertificate :
    HasCocycleCertificate 7
      (generatorPermutation model12E.x model12E.y model12E.z) residual12E := by
  rw [← permutation12E_eq_model]
  exact table12E_cocycleCertificate

end

end Submission.Section7LowIndexCertificates
-/
