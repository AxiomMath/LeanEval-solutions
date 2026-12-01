module

public import LeanEval.Ore.Sporadic.MLoc.X25.CertAlg

/-!
# X25, Step C: invariance of the quadratic form along `im (A⁻¹ - 1)`

If `(Q + Qᵀ) Nᵀ = 0` and `N Q Nᵀ` is antisymmetric then `qf Q (a + w N) = qf Q a`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

namespace X25

open scoped Matrix

theorem qf_add (Q : Matrix (Fin 6) (Fin 6) (ZMod 5)) (a b : Fin 6 → ZMod 5) :
    qf Q (a + b) = qf Q a + qf Q b + Matrix.vecMul a (Q + Qᵀ) ⬝ᵥ b := by
  simp only [qf_eq, Matrix.vecMul, dotProduct, Fin.sum_univ_six, Matrix.add_apply, Matrix.transpose_apply,
    Pi.add_apply]
  ring

theorem qf_vecMul (Q N : Matrix (Fin 6) (Fin 6) (ZMod 5)) (x : Fin 6 → ZMod 5) :
    qf Q (Matrix.vecMul x N) = qf (N * Q * Nᵀ) x := by
  rw [qf_eq, qf_eq]
  exact bil_aux x N N Q

theorem qf_transpose (X : Matrix (Fin 6) (Fin 6) (ZMod 5)) (w : Fin 6 → ZMod 5) :
    qf Xᵀ w = qf X w := by
  simp only [qf_eq, Matrix.transpose_apply, Fin.sum_univ_six]
  ring

theorem qf_add_mat (X Y : Matrix (Fin 6) (Fin 6) (ZMod 5)) (w : Fin 6 → ZMod 5) :
    qf (X + Y) w = qf X w + qf Y w := by
  simp only [qf_eq, Matrix.add_apply, Fin.sum_univ_six]
  ring

theorem qf_antisym (X : Matrix (Fin 6) (Fin 6) (ZMod 5)) (hX : X + Xᵀ = 0) (w : Fin 6 → ZMod 5) :
    qf X w = 0 := by
  have h : qf X w + qf X w = 0 := by
    have := qf_add_mat X Xᵀ w
    rw [hX, qf_zero, qf_transpose] at this
    exact this.symm
  have h2 : (2 : ZMod 5) * qf X w = 0 := by rw [two_mul]; exact h
  have key : ∀ z : ZMod 5, 2 * z = 0 → z = 0 := by decide
  exact key _ h2

theorem qf_shift (Q N : Matrix (Fin 6) (Fin 6) (ZMod 5)) (h1 : (Q + Qᵀ) * Nᵀ = 0)
    (h2 : N * Q * Nᵀ + (N * Q * Nᵀ)ᵀ = 0) (a w : Fin 6 → ZMod 5) :
    qf Q (a + Matrix.vecMul w N) = qf Q a := by
  rw [qf_add, qf_vecMul, qf_antisym _ h2,
    show Matrix.vecMul w N = Nᵀ *ᵥ w from (Matrix.mulVec_transpose N w).symm, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, h1]
  simp

end X25

end CFSG.LeanEval.Ore.M.C5B
