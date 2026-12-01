module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinear
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexModels

@[expose] public section

/-! Balanced explicit row-reduction certificate for low-index model 12G. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

def forward12G (g : Generator) (i : Fin 12) : Fin 12 :=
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
  | 2, 0 => 7
  | 2, 1 => 10
  | 2, 2 => 5
  | 2, 3 => 9
  | 2, 4 => 8
  | 2, 5 => 2
  | 2, 6 => 11
  | 2, 7 => 0
  | 2, 8 => 4
  | 2, 9 => 3
  | 2, 10 => 1
  | 2, 11 => 6
  | _, _ => i

def backward12G (g : Generator) (i : Fin 12) : Fin 12 :=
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
  | 2, 0 => 7
  | 2, 1 => 10
  | 2, 2 => 5
  | 2, 3 => 9
  | 2, 4 => 8
  | 2, 5 => 2
  | 2, 6 => 11
  | 2, 7 => 0
  | 2, 8 => 4
  | 2, 9 => 3
  | 2, 10 => 1
  | 2, 11 => 6
  | _, _ => i

def tablePermutation12G (g : Generator) : Equiv.Perm (Fin 12) where
  toFun := forward12G g
  invFun := backward12G g
  left_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases g <;> fin_cases i <;> rfl

def permutation12G : Generator → Equiv.Perm (Fin 12) :=
  tablePermutation12G

theorem permutation12G_eq_model :
    permutation12G = generatorPermutation model12G.x model12G.y model12G.z := by
  funext g
  apply Equiv.ext
  intro i
  fin_cases g <;> fin_cases i <;> rfl

def residual12G : Coordinate 12 → ZMod 7 := fun i ↦
  match coordinateIndex 12 i with
  | 0 => 6
  | 2 => 1
  | 3 => 6
  | 5 => 1
  | 7 => 6
  | 8 => 1
  | 9 => 6
  | 10 => 1
  | _ => 0

def extract12G : Matrix (Parameter 12) (Coordinate 12) (ZMod 7) := fun i j ↦
  match parameterIndex 12 i, coordinateIndex 12 j with
  | 0, 11 => 1
  | 0, 19 => 6
  | 0, 21 => 1
  | 0, 29 => 6
  | 0, 31 => 1
  | 1, 22 => 6
  | 1, 23 => 1
  | 1, 32 => 6
  | 1, 34 => 1
  | 2, 11 => 1
  | 2, 21 => 1
  | 3, 11 => 1
  | 3, 33 => 1
  | 4, 23 => 1
  | 5, 11 => 1
  | 5, 21 => 1
  | 5, 29 => 6
  | 6, 35 => 1
  | 7, 11 => 1
  | 7, 19 => 6
  | 7, 21 => 1
  | 7, 29 => 6
  | 8, 23 => 1
  | 8, 32 => 6
  | 9, 11 => 1
  | 10, 22 => 6
  | 10, 23 => 1
  | 10, 32 => 6
  | 12, 10 => 1
  | 12, 22 => 6
  | 12, 23 => 1
  | 12, 32 => 6
  | _, _ => 0

def correct12G : Matrix (Coordinate 12) (Fin 6 × Fin 12) (ZMod 7) := fun i j ↦
  match coordinateIndex 12 i, equationIndex 12 j with
  | 0, 0 => 2
  | 0, 3 => 1
  | 0, 6 => 1
  | 0, 9 => 2
  | 0, 13 => 6
  | 0, 16 => 6
  | 0, 20 => 6
  | 0, 25 => 5
  | 0, 26 => 6
  | 0, 28 => 6
  | 0, 30 => 6
  | 0, 36 => 1
  | 0, 38 => 1
  | 0, 48 => 1
  | 0, 49 => 1
  | 0, 50 => 1
  | 0, 60 => 6
  | 0, 61 => 1
  | 1, 9 => 6
  | 1, 12 => 6
  | 1, 14 => 6
  | 1, 16 => 1
  | 1, 17 => 6
  | 1, 25 => 2
  | 1, 30 => 1
  | 1, 37 => 1
  | 1, 49 => 6
  | 1, 50 => 6
  | 1, 60 => 1
  | 1, 61 => 6
  | 2, 0 => 6
  | 2, 3 => 6
  | 2, 6 => 6
  | 2, 9 => 6
  | 2, 12 => 1
  | 2, 13 => 1
  | 2, 14 => 1
  | 2, 17 => 1
  | 2, 20 => 1
  | 2, 26 => 1
  | 2, 28 => 1
  | 2, 36 => 6
  | 2, 37 => 6
  | 2, 38 => 6
  | 2, 48 => 6
  | 3, 0 => 1
  | 3, 3 => 1
  | 3, 6 => 1
  | 3, 9 => 1
  | 3, 12 => 6
  | 3, 13 => 6
  | 3, 14 => 6
  | 3, 17 => 6
  | 3, 20 => 6
  | 3, 24 => 6
  | 3, 26 => 6
  | 3, 28 => 6
  | 3, 37 => 1
  | 3, 38 => 1
  | 3, 48 => 1
  | 3, 60 => 1
  | 4, 0 => 6
  | 4, 6 => 6
  | 4, 9 => 6
  | 4, 13 => 1
  | 4, 16 => 1
  | 4, 20 => 1
  | 4, 24 => 1
  | 4, 25 => 1
  | 4, 26 => 1
  | 4, 28 => 1
  | 4, 30 => 1
  | 4, 38 => 6
  | 4, 48 => 6
  | 4, 49 => 6
  | 4, 61 => 6
  | 5, 12 => 1
  | 5, 14 => 1
  | 5, 16 => 6
  | 5, 17 => 1
  | 5, 25 => 6
  | 5, 30 => 6
  | 5, 37 => 6
  | 5, 49 => 1
  | 5, 60 => 6
  | 5, 61 => 1
  | 6, 0 => 5
  | 6, 3 => 6
  | 6, 6 => 6
  | 6, 9 => 5
  | 6, 13 => 1
  | 6, 16 => 1
  | 6, 20 => 1
  | 6, 24 => 1
  | 6, 25 => 2
  | 6, 26 => 1
  | 6, 28 => 1
  | 6, 30 => 2
  | 6, 36 => 6
  | 6, 38 => 6
  | 6, 48 => 6
  | 6, 49 => 5
  | 6, 50 => 6
  | 6, 60 => 1
  | 6, 61 => 6
  | 7, 0 => 2
  | 7, 3 => 1
  | 7, 6 => 2
  | 7, 9 => 2
  | 7, 12 => 6
  | 7, 13 => 5
  | 7, 14 => 6
  | 7, 16 => 6
  | 7, 17 => 6
  | 7, 20 => 5
  | 7, 24 => 6
  | 7, 25 => 6
  | 7, 26 => 6
  | 7, 28 => 6
  | 7, 30 => 6
  | 7, 36 => 1
  | 7, 37 => 1
  | 7, 38 => 2
  | 7, 48 => 1
  | 7, 49 => 1
  | 7, 61 => 1
  | 8, 12 => 1
  | 8, 13 => 1
  | 8, 14 => 1
  | 8, 17 => 1
  | 8, 20 => 1
  | 8, 25 => 6
  | 8, 30 => 6
  | 8, 37 => 6
  | 8, 38 => 6
  | 8, 49 => 1
  | 8, 50 => 1
  | 8, 60 => 6
  | 9, 9 => 1
  | 12, 12 => 1
  | 12, 14 => 1
  | 12, 24 => 1
  | 12, 60 => 6
  | 13, 13 => 1
  | 13, 16 => 1
  | 13, 25 => 1
  | 13, 61 => 6
  | 14, 14 => 1
  | 15, 14 => 6
  | 15, 24 => 6
  | 15, 60 => 1
  | 16, 16 => 1
  | 17, 17 => 1
  | 18, 16 => 6
  | 18, 25 => 6
  | 18, 61 => 1
  | 20, 20 => 1
  | 24, 24 => 1
  | 25, 25 => 1
  | 26, 26 => 1
  | 27, 27 => 1
  | 28, 28 => 1
  | 30, 30 => 1
  | _, _ => 0

end

end Submission.Section7LowIndexCertificates

/- The row computations and assembly live in the split `Rows`/`Proof`
modules so each kernel reduction remains small. -/

/-
private theorem model12G_row_0_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (0, 0) j = delta (0, 0) j := by
  revert j
  decide +kernel

private theorem model12G_row_0_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (0, 1) j = delta (0, 1) j := by
  revert j
  decide +kernel

private theorem model12G_row_0_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (0, 2) j = delta (0, 2) j := by
  revert j
  decide +kernel

private theorem model12G_row_0_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (0, 3) j = delta (0, 3) j := by
  revert j
  decide +kernel

private theorem model12G_row_0_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (0, 4) j = delta (0, 4) j := by
  revert j
  decide +kernel

private theorem model12G_row_0_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (0, 5) j = delta (0, 5) j := by
  revert j
  decide +kernel

private theorem model12G_row_0_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (0, 6) j = delta (0, 6) j := by
  revert j
  decide +kernel

private theorem model12G_row_0_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (0, 7) j = delta (0, 7) j := by
  revert j
  decide +kernel

private theorem model12G_row_0_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (0, 8) j = delta (0, 8) j := by
  revert j
  decide +kernel

private theorem model12G_row_0_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (0, 9) j = delta (0, 9) j := by
  revert j
  decide +kernel

private theorem model12G_row_0_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (0, 10) j = delta (0, 10) j := by
  revert j
  decide +kernel

private theorem model12G_row_0_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (0, 11) j = delta (0, 11) j := by
  revert j
  decide +kernel

private theorem model12G_row_1_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (1, 0) j = delta (1, 0) j := by
  revert j
  decide +kernel

private theorem model12G_row_1_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (1, 1) j = delta (1, 1) j := by
  revert j
  decide +kernel

private theorem model12G_row_1_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (1, 2) j = delta (1, 2) j := by
  revert j
  decide +kernel

private theorem model12G_row_1_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (1, 3) j = delta (1, 3) j := by
  revert j
  decide +kernel

private theorem model12G_row_1_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (1, 4) j = delta (1, 4) j := by
  revert j
  decide +kernel

private theorem model12G_row_1_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (1, 5) j = delta (1, 5) j := by
  revert j
  decide +kernel

private theorem model12G_row_1_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (1, 6) j = delta (1, 6) j := by
  revert j
  decide +kernel

private theorem model12G_row_1_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (1, 7) j = delta (1, 7) j := by
  revert j
  decide +kernel

private theorem model12G_row_1_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (1, 8) j = delta (1, 8) j := by
  revert j
  decide +kernel

private theorem model12G_row_1_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (1, 9) j = delta (1, 9) j := by
  revert j
  decide +kernel

private theorem model12G_row_1_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (1, 10) j = delta (1, 10) j := by
  revert j
  decide +kernel

private theorem model12G_row_1_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (1, 11) j = delta (1, 11) j := by
  revert j
  decide +kernel

private theorem model12G_row_2_0 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (2, 0) j = delta (2, 0) j := by
  revert j
  decide +kernel

private theorem model12G_row_2_1 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (2, 1) j = delta (2, 1) j := by
  revert j
  decide +kernel

private theorem model12G_row_2_2 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (2, 2) j = delta (2, 2) j := by
  revert j
  decide +kernel

private theorem model12G_row_2_3 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (2, 3) j = delta (2, 3) j := by
  revert j
  decide +kernel

private theorem model12G_row_2_4 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (2, 4) j = delta (2, 4) j := by
  revert j
  decide +kernel

private theorem model12G_row_2_5 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (2, 5) j = delta (2, 5) j := by
  revert j
  decide +kernel

private theorem model12G_row_2_6 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (2, 6) j = delta (2, 6) j := by
  revert j
  decide +kernel

private theorem model12G_row_2_7 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (2, 7) j = delta (2, 7) j := by
  revert j
  decide +kernel

private theorem model12G_row_2_8 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (2, 8) j = delta (2, 8) j := by
  revert j
  decide +kernel

private theorem model12G_row_2_9 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (2, 9) j = delta (2, 9) j := by
  revert j
  decide +kernel

private theorem model12G_row_2_10 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (2, 10) j = delta (2, 10) j := by
  revert j
  decide +kernel

private theorem model12G_row_2_11 (j : Coordinate 12) :
    certificateEntry 7 permutation12G residual12G extract12G correct12G
      (2, 11) j = delta (2, 11) j := by
  revert j
  decide +kernel

private theorem table12G_cocycleCertificate :
    HasCocycleCertificate 7 permutation12G residual12G := by
  refine ⟨extract12G, correct12G, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model12G_row_0_0 j
    · exact model12G_row_0_1 j
    · exact model12G_row_0_2 j
    · exact model12G_row_0_3 j
    · exact model12G_row_0_4 j
    · exact model12G_row_0_5 j
    · exact model12G_row_0_6 j
    · exact model12G_row_0_7 j
    · exact model12G_row_0_8 j
    · exact model12G_row_0_9 j
    · exact model12G_row_0_10 j
    · exact model12G_row_0_11 j
  · fin_cases i
    · exact model12G_row_1_0 j
    · exact model12G_row_1_1 j
    · exact model12G_row_1_2 j
    · exact model12G_row_1_3 j
    · exact model12G_row_1_4 j
    · exact model12G_row_1_5 j
    · exact model12G_row_1_6 j
    · exact model12G_row_1_7 j
    · exact model12G_row_1_8 j
    · exact model12G_row_1_9 j
    · exact model12G_row_1_10 j
    · exact model12G_row_1_11 j
  · fin_cases i
    · exact model12G_row_2_0 j
    · exact model12G_row_2_1 j
    · exact model12G_row_2_2 j
    · exact model12G_row_2_3 j
    · exact model12G_row_2_4 j
    · exact model12G_row_2_5 j
    · exact model12G_row_2_6 j
    · exact model12G_row_2_7 j
    · exact model12G_row_2_8 j
    · exact model12G_row_2_9 j
    · exact model12G_row_2_10 j
    · exact model12G_row_2_11 j

theorem model12G_cocycleCertificate :
    HasCocycleCertificate 7
      (generatorPermutation model12G.x model12G.y model12G.z) residual12G := by
  rw [← permutation12G_eq_model]
  exact table12G_cocycleCertificate

end

end Submission.Section7LowIndexCertificates
-/
