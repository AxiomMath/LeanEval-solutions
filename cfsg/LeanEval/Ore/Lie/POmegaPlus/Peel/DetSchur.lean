module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinant and the Schur complement at a pivot `1` in position `(0,0)`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {K : Type} [Field K]

theorem det_schur_fin (n : ℕ) (N : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (h : N 0 0 = 1) :
    N.det = (Matrix.of fun i j : Fin n => N i.succ j.succ - N i.succ 0 * N 0 j.succ).det := by
  set e : Fin (n + 1) ≃ Fin n ⊕ PUnit.{1} := (finSuccEquiv n).trans (Equiv.optionEquivSumPUnit (Fin n)) with he
  have h1 : N.det = (N.submatrix e.symm e.symm).det := (Matrix.det_submatrix_equiv_self e.symm N).symm
  have h2 : N.submatrix e.symm e.symm = Matrix.fromBlocks (Matrix.of fun i j : Fin n => N i.succ j.succ)
      (Matrix.of fun i (_ : PUnit.{1}) => N i.succ 0) (Matrix.of fun (_ : PUnit.{1}) j => N 0 j.succ)
      (Matrix.of fun (_ : PUnit.{1}) (_ : PUnit.{1}) => N 0 0) := by
    ext (i | i) (j | j) <;> simp [he, Matrix.fromBlocks]
  rw [h1, h2]
  have hD : (Matrix.of fun (_ : PUnit.{1}) (_ : PUnit.{1}) => N 0 0 : Matrix PUnit.{1} PUnit.{1} K) = 1 := by
    ext a b; simp [h, Matrix.one_apply]
  rw [hD]
  haveI : Invertible (1 : Matrix PUnit.{1} PUnit.{1} K) := invertibleOne
  rw [Matrix.det_fromBlocks₂₂]
  simp
  congr 1
  ext i j
  simp [Matrix.mul_apply]

end CFSG.LeanEval.Ore
