module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SL
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Finiteness.Nilpotent
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Unipotent matrices: determinant, triangular examples (node `w-unip`)
-/

public section

namespace NikolovSegal.Quasisimple.Width

open Matrix Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- `1 + N` has determinant `1` for nilpotent `N`. -/
theorem det_one_add_of_isNilpotent (N : Matrix ι ι K) (h : IsNilpotent N) : (1 + N).det = 1 := by
  have hl : IsNilpotent (Matrix.toLin' N) := (Matrix.isNilpotent_toLin'_iff N).2 h
  have h1 : N.charpoly = X ^ Fintype.card ι := by
    have h2 := hl.charpoly_eq_X_pow_finrank
    have h3 := LinearMap.charpoly_toMatrix (Matrix.toLin' N) (Pi.basisFun K ι)
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at h3
    rw [h3, h2]; simp
  have h4 := congrArg (Polynomial.eval (-1 : K)) h1
  rw [Matrix.eval_charpoly] at h4
  simp at h4
  have e : ((diagonal fun _ : ι => (-1 : K)) - N) = -(1 + N) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [diagonal_apply]; ring
    · simp [diagonal_apply, hij, one_apply_ne hij]
  rw [e, Matrix.det_neg] at h4
  have hne : ((-1 : K) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  exact mul_left_cancel₀ hne (by rw [h4, mul_one])

/-- The element `1 + N` of `SL` for a nilpotent `N`. -/
@[expose] def slOfNilpotent (N : Matrix ι ι K) (h : IsNilpotent N) : SpecialLinearGroup ι K :=
  ⟨1 + N, det_one_add_of_isNilpotent N h⟩

theorem slOfNilpotent_coe (N : Matrix ι ι K) (h : IsNilpotent N) :
    ((slOfNilpotent N h : SpecialLinearGroup ι K) : Matrix ι ι K) = 1 + N := rfl

/-- A square-zero matrix is nilpotent. -/
theorem isNilpotent_of_mul_self_eq_zero {N : Matrix ι ι K} (h : N * N = 0) : IsNilpotent N :=
  ⟨2, by rw [pow_two, h]⟩

/-- A strictly upper triangular matrix over a linearly ordered index set is nilpotent. -/
theorem isNilpotent_of_upperTriangular_diag_zero [LinearOrder ι] {N : Matrix ι ι K}
    (hN : N.IsUpperTriangular) (hd : ∀ i, N i i = 0) : IsNilpotent N := by
  have h1 : N.charpoly = X ^ Fintype.card ι := by
    rw [Matrix.charpoly_of_upperTriangular N hN]
    simp [hd]
  refine ⟨Fintype.card ι, ?_⟩
  have := Matrix.aeval_self_charpoly N
  rwa [h1, map_pow, aeval_X] at this

/-- A strictly lower triangular matrix over a linearly ordered index set is nilpotent. -/
theorem isNilpotent_of_lowerTriangular_diag_zero [LinearOrder ι] {N : Matrix ι ι K}
    (hN : N.IsLowerTriangular) (hd : ∀ i, N i i = 0) : IsNilpotent N := by
  have hT : N.transpose.IsUpperTriangular := by
    intro i j hij
    exact hN (i := j) (j := i) (OrderDual.toDual_lt_toDual.2 hij)
  have := isNilpotent_of_upperTriangular_diag_zero hT (fun i => by simp [hd])
  rwa [Matrix.isNilpotent_transpose_iff] at this

end NikolovSegal.Quasisimple.Width
