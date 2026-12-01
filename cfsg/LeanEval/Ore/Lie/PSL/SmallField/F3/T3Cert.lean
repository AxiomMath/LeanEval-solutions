module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZDefs

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Polynomial CFSG.LeanEval.Ore

variable {K : Type*} [Field K]

/-- sum of the principal `2 × 2` minors of a `3 × 3` matrix -/
@[expose] def c2m (M : Matrix (Fin 3) (Fin 3) K) : K :=
  (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
    (M 1 1 * M 2 2 - M 1 2 * M 2 1)

theorem charpoly_fin_three' (M : Matrix (Fin 3) (Fin 3) K) :
    M.charpoly = X ^ 3 - C (M.trace) * X ^ 2 + C (c2m M) * X - C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  have hd : M.det = M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
      M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 := Matrix.det_fin_three M
  have htr : M.trace = M 0 0 + M 1 1 + M 2 2 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  rw [hd, htr, c2m]
  simp [Matrix.charmatrix_apply, Matrix.one_apply]
  ring

theorem isCyclicVec_of_unit_krylov {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (v : Fin m → K)
    (h : IsUnit (krylovMat M v)) : IsCyclicVec M v := by
  intro x
  obtain ⟨y, hy⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 h) x
  refine ⟨∑ j : Fin m, C (y j) * X ^ (j : ℕ), ?_⟩
  have hP : aeval M (∑ j : Fin m, C (y j) * X ^ (j : ℕ)) = ∑ j : Fin m, y j • M ^ (j : ℕ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [← hy, hP, Matrix.sum_mulVec]
  ext i
  simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [krylovMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem clsZ_of_nums (M : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) (htr : M.trace = 1)
    (hc2 : c2m M = 1) (hdet : M.det = 1) (hkr : IsUnit (krylovMat M v)) : ClsZ M := by
  refine ⟨?_, v, isCyclicVec_of_unit_krylov M v hkr⟩
  rw [charpoly_fin_three', htr, hc2, hdet]
  simp only [map_one]
  ring

theorem rfactZ_of_cert (A B E Ei : Matrix (Fin 3) (Fin 3) K) (vB vE f φ c0 r0 : Fin 3 → K)
    (hBE : A = B * E) (hEEi : E * Ei = 1)
    (hB1 : B.trace = 1) (hB2 : c2m B = 1) (hB3 : B.det = 1) (hB4 : IsUnit (krylovMat B vB))
    (hE1 : Ei.trace = 1) (hE2 : c2m Ei = 1) (hE3 : Ei.det = 1) (hE4 : IsUnit (krylovMat Ei vE))
    (hφ1 : φ ᵥ* (B - 1) = 0) (hφ2 : φ ⬝ᵥ c0 ≠ 0)
    (hf1 : f ≠ 0) (hf2 : (E - 1) *ᵥ f = 0) (hf3 : r0 ⬝ᵥ f ≠ 0) : RFactZ A c0 r0 := by
  refine ⟨B, E, clsZ_of_nums B vB hB1 hB2 hB3 hB4, ?_, hBE, ?_, f, hf1, hf2, hf3⟩
  · rw [Matrix.inv_eq_right_inv hEEi]
    exact clsZ_of_nums Ei vE hE1 hE2 hE3 hE4
  · rintro ⟨y, hy⟩
    apply hφ2
    have : (B - 1).mulVecLin y = c0 := hy
    rw [Matrix.mulVecLin_apply] at this
    rw [← this, Matrix.dotProduct_mulVec, hφ1]
    simp

end CFSG.LeanEval.Ore.F3
