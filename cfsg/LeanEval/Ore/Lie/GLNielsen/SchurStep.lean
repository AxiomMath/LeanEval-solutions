module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# N4 (part): the shift `g' = g - a S` and the Schur complement `[[B, D], [0, -S⁻¹ C']]`

Index type `Fin 2 ⊕ (κ ⊕ Fin 2)` (blocks `a | l | g`).
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `[0 | Z]` : `Fin 2 × (κ ⊕ Fin 2)` -/
@[expose] def rowG (Z : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (κ ⊕ Fin 2) K := fromCols 0 Z
/-- `[0 ; Z]` : `(κ ⊕ Fin 2) × Fin 2` -/
@[expose] def colG (Z : Matrix (Fin 2) (Fin 2) K) : Matrix (κ ⊕ Fin 2) (Fin 2) K := fromRows 0 Z

/-- normal form `[[0, [0 C']], [[0;1], [[B, D],[X, Y]]]]` (columns: images of `a | l | g`) -/
@[expose] def NF0 (C' : Matrix (Fin 2) (Fin 2) K) (Bm : Matrix κ κ K) (Dm : Matrix κ (Fin 2) K)
    (Xm : Matrix (Fin 2) κ K) (Ym : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2 ⊕ (κ ⊕ Fin 2)) (Fin 2 ⊕ (κ ⊕ Fin 2)) K :=
  fromBlocks 0 (rowG C') (colG 1) (fromBlocks Bm Dm Xm Ym)

/-- shift matrix `[[1, [0 S]], [0, 1]]` -/
@[expose] def shiftE (S : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2 ⊕ (κ ⊕ Fin 2)) (Fin 2 ⊕ (κ ⊕ Fin 2)) K := fromBlocks 1 (rowG S) 0 1

theorem shiftE_mul_neg (S : Matrix (Fin 2) (Fin 2) K) :
    shiftE (κ := κ) S * shiftE (-S) = 1 ∧ shiftE (κ := κ) (-S) * shiftE S = 1 := by
  have h : ∀ T : Matrix (Fin 2) (Fin 2) K, rowG (κ := κ) (-T) = -rowG T := by
    intro T; simp [rowG, fromCols_neg]
  constructor <;>
  · simp [shiftE, h, fromBlocks_multiply, fromBlocks_one]

theorem rowG_mul_colG (S : Matrix (Fin 2) (Fin 2) K) : rowG (κ := κ) S * colG 1 = S := by
  simp [rowG, colG, fromCols_mul_fromRows]

theorem colG_mul_rowG {κ' : Type*} [Fintype κ'] (A B : Matrix (Fin 2) (Fin 2) K) :
    colG (κ := κ) A * rowG (κ := κ') B = fromBlocks 0 0 0 (A * B) := by
  simp only [rowG, colG, fromRows_mul_fromCols]
  ext (_ | _) (_ | _) <;> simp

theorem shift_conj (S C' : Matrix (Fin 2) (Fin 2) K) (Bm : Matrix κ κ K) (Dm : Matrix κ (Fin 2) K)
    (Xm : Matrix (Fin 2) κ K) (Ym : Matrix (Fin 2) (Fin 2) K) :
    shiftE S * NF0 C' Bm Dm Xm Ym * shiftE (-S) =
      fromBlocks S (rowG C' + rowG S * fromBlocks Bm Dm Xm Ym - S * rowG S) (colG 1)
        (fromBlocks Bm Dm Xm Ym - colG 1 * rowG S) := by
  have h : rowG (κ := κ) (-S) = -rowG S := by simp [rowG, fromCols_neg]
  simp [shiftE, NF0, h, fromBlocks_multiply, rowG_mul_colG]
  constructor <;> abel

theorem schur_compl {S : Matrix (Fin 2) (Fin 2) K} (hS : IsUnit S.det) (C' : Matrix (Fin 2) (Fin 2) K)
    (Bm : Matrix κ κ K) (Dm : Matrix κ (Fin 2) K)
    (Xm : Matrix (Fin 2) κ K) (Ym : Matrix (Fin 2) (Fin 2) K) :
    (fromBlocks Bm Dm Xm Ym - colG 1 * rowG S) -
      colG 1 * S⁻¹ * (rowG C' + rowG S * fromBlocks Bm Dm Xm Ym - S * rowG S) =
      fromBlocks Bm Dm 0 (-(S⁻¹ * C')) := by
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have k1 : S⁻¹ * (S * Xm) = Xm := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have k2 : S⁻¹ * (S * S) = S := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have k3 : S⁻¹ * (S * Ym) = Ym := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have e1 := fun i j => congrFun (congrFun k1 i) j
  have e2 := fun i j => congrFun (congrFun k2 i) j
  have e3 := fun i j => congrFun (congrFun k3 i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
  ext (i | i) (j | j)
  all_goals simp [rowG, colG, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.sub_apply,
    Matrix.add_apply, fromBlocks, Matrix.one_apply, Fin.sum_univ_two]
  all_goals first
    | linear_combination (-1 : K) * e1 i j
    | linear_combination (-1 : K) * e3 i j + e2 i j

end CFSG.LeanEval.Ore.GLNielsen
