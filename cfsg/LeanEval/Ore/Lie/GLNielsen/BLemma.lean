module

public import LeanEval.Ore.Lie.GLNielsen.BRev

/-!
# The B-lemma, from the tuning lemma by block reversal
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K] {n m : ℕ}

theorem cycS_apply (i j : Fin n) : cycS K n i j = if finRotate n i = j then 1 else 0 := by
  simp [cycS, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

theorem cycS_transpose_mul_bl : (cycS K n).transpose * cycS K n = 1 := by
  rw [cycS, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel]
  ext i j
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply]

theorem isCyc_submatrix_equiv {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ ι)
    {B : Matrix ι ι K} {f : K[X]} (h : IsCyc B f) : IsCyc (B.submatrix e e) f := by
  have h1 : B.submatrix e e = Matrix.reindex e.symm e.symm B := by
    rw [Matrix.reindex_apply]; simp
  rw [h1]
  refine ⟨by rw [Matrix.charpoly_reindex, h.1], ?_⟩
  have := minpoly.algEquiv_eq (Matrix.reindexAlgEquiv K K e.symm) B
  rw [Matrix.reindexAlgEquiv_apply] at this
  rw [this, h.2]

end CFSG.LeanEval.Ore.GLNielsen
