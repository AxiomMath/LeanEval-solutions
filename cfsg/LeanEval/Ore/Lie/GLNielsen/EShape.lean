module

public import LeanEval.Ore.Lie.GLNielsen.RegNil3
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The matrix `S * U` for the cyclic shift `S` and upper triangular `U`

`S * U = N(U) + e_{n} (row 0 of U)` where `N(U)` is `U` shifted up by one row.
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K]

/-- cyclic shift: `S e_j = e_{j-1}` -/
@[expose] def cycS (K : Type*) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Equiv.Perm.permMatrix K (finRotate n)

theorem cycS_mul_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (cycS K n * U) i j = U (finRotate n i) j := by
  simp [cycS, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

theorem det_cycS (n : ℕ) : (cycS K (n + 1)).det = (-1) ^ n := by
  rw [cycS, Matrix.det_permutation, sign_finRotate]
  simp

/-- `U` shifted up by one row, last row zero -/
@[expose] def Nof {n : ℕ} (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => if h : i.val < n then U ⟨i.val + 1, by omega⟩ j else 0

theorem cycS_mul_eq {n : ℕ} (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    cycS K (n + 1) * U = Nof U + vecMulVec (evec K (n + 1)) (fun j => U 0 j) := by
  ext i j
  rw [cycS_mul_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
  by_cases hi : i.val < n
  · have hne : i ≠ Fin.last n := by
      intro h; rw [h] at hi; simp at hi
    have h1 : finRotate (n + 1) i = ⟨i.val + 1, by omega⟩ := by
      apply Fin.ext; rw [coe_finRotate, if_neg hne]
    have h2 : evec K (n + 1) i = 0 := by
      simp only [evec, lastIdx]
      rw [Pi.single_apply, if_neg]
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [h1, h2, zero_mul, add_zero]
    simp [Nof, hi]
  · have hi' : i = Fin.last n := Fin.ext (by have := i.2; simp; omega)
    have h1 : finRotate (n + 1) i = 0 := by rw [hi']; simp
    have h2 : evec K (n + 1) i = 1 := by
      simp only [evec, lastIdx]
      rw [Pi.single_apply, if_pos]
      apply Fin.ext; simp [hi']
    rw [h1, h2, one_mul]
    simp [Nof, hi]

end CFSG.LeanEval.Ore.GLNielsen
