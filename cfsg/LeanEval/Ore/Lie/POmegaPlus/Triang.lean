module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Inverse of a unit (lower/upper) triangular matrix
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem det_eq_one_of_lower {L : Matrix (Fin n) (Fin n) K} (hL : L.IsLowerTriangular)
    (hd : ∀ i, L i i = 1) : L.det = 1 := by
  rw [Matrix.det_of_lowerTriangular L hL]; simp [hd]

theorem det_eq_one_of_upper {L : Matrix (Fin n) (Fin n) K} (hL : L.IsUpperTriangular)
    (hd : ∀ i, L i i = 1) : L.det = 1 := by
  rw [Matrix.det_of_upperTriangular hL]; simp [hd]

theorem inv_lower {L : Matrix (Fin n) (Fin n) K} (hL : L.IsLowerTriangular)
    (hd : ∀ i, L i i = 1) : L⁻¹.IsLowerTriangular ∧ ∀ i, L⁻¹ i i = 1 := by
  have hdet : IsUnit L.det := by rw [det_eq_one_of_lower hL hd]; exact isUnit_one
  haveI : Invertible L := (Matrix.isUnit_iff_isUnit_det L).2 hdet |>.nonempty_invertible.some
  have hinv : L⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL
  refine ⟨hinv, fun i => ?_⟩
  have h1 : (L⁻¹ * L) i i = 1 := by rw [Matrix.nonsing_inv_mul _ hdet]; simp
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · rwa [hd, mul_one] at h1
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · have : L k i = 0 := hL h
      rw [this, mul_zero]
    · have : L⁻¹ i k = 0 := hinv h
      rw [this, zero_mul]
  · simp

theorem inv_upper {L : Matrix (Fin n) (Fin n) K} (hL : L.IsUpperTriangular)
    (hd : ∀ i, L i i = 1) : L⁻¹.IsUpperTriangular ∧ ∀ i, L⁻¹ i i = 1 := by
  have hdet : IsUnit L.det := by rw [det_eq_one_of_upper hL hd]; exact isUnit_one
  haveI : Invertible L := (Matrix.isUnit_iff_isUnit_det L).2 hdet |>.nonempty_invertible.some
  have hinv : L⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL
  refine ⟨hinv, fun i => ?_⟩
  have h1 : (L⁻¹ * L) i i = 1 := by rw [Matrix.nonsing_inv_mul _ hdet]; simp
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · rwa [hd, mul_one] at h1
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · have : L⁻¹ i k = 0 := hinv h
      rw [this, zero_mul]
    · have : L k i = 0 := hL h
      rw [this, mul_zero]
  · simp

theorem transpose_lower {L : Matrix (Fin n) (Fin n) K} (h : L.IsLowerTriangular) :
    Lᵀ.IsUpperTriangular := fun i j hij => h hij

theorem transpose_upper {L : Matrix (Fin n) (Fin n) K} (h : L.IsUpperTriangular) :
    Lᵀ.IsLowerTriangular := fun i j hij => h hij

end CFSG.LeanEval.Ore
