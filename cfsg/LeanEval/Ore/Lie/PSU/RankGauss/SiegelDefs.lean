module

public import LeanEval.Ore.Lie.PSU.RankGauss.IxGroup

/-!
# SU₆ Siegel cell: block calculus and the Siegel objects (S1)

`blocks6 A B C D` is the `6 × 6` matrix with `3 × 3` blocks; `upperG`, `lowerG` (unipotent, char 2)
and `levG` (Levi) are elements of `GL₆` lying in `Un σ 6`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K]

/-- the four blocks of a `6 × 6` matrix -/
@[expose] def blkA (A : Matrix (Fin 6) (Fin 6) K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => A (Fin.castAdd 3 i) (Fin.castAdd 3 j)
@[expose] def blkB (A : Matrix (Fin 6) (Fin 6) K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => A (Fin.castAdd 3 i) (Fin.natAdd 3 j)
@[expose] def blkC (A : Matrix (Fin 6) (Fin 6) K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => A (Fin.natAdd 3 i) (Fin.castAdd 3 j)
@[expose] def blkD (A : Matrix (Fin 6) (Fin 6) K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => A (Fin.natAdd 3 i) (Fin.natAdd 3 j)

/-- assemble a `6 × 6` matrix from `3 × 3` blocks -/
@[expose] def blocks6 (A B C D : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 6) (Fin 6) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)

theorem fin6_cases : ∀ i : Fin 6, (∃ a : Fin 3, i = Fin.castAdd 3 a) ∨ (∃ a : Fin 3, i = Fin.natAdd 3 a) := by
  decide

theorem blocks6_apply_cc (A B C D : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    blocks6 A B C D (Fin.castAdd 3 i) (Fin.castAdd 3 j) = A i j := by
  simp only [blocks6, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    Matrix.fromBlocks_apply₁₁]
theorem blocks6_apply_cn (A B C D : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    blocks6 A B C D (Fin.castAdd 3 i) (Fin.natAdd 3 j) = B i j := by
  simp only [blocks6, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂]
theorem blocks6_apply_nc (A B C D : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    blocks6 A B C D (Fin.natAdd 3 i) (Fin.castAdd 3 j) = C i j := by
  simp only [blocks6, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₁]
theorem blocks6_apply_nn (A B C D : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    blocks6 A B C D (Fin.natAdd 3 i) (Fin.natAdd 3 j) = D i j := by
  simp only [blocks6, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₂₂]

@[simp] theorem blkA_blocks6 (A B C D : Matrix (Fin 3) (Fin 3) K) : blkA (blocks6 A B C D) = A := by
  ext i j; simp only [blkA, Matrix.of_apply]; exact blocks6_apply_cc _ _ _ _ i j
@[simp] theorem blkB_blocks6 (A B C D : Matrix (Fin 3) (Fin 3) K) : blkB (blocks6 A B C D) = B := by
  ext i j; simp only [blkB, Matrix.of_apply]; exact blocks6_apply_cn _ _ _ _ i j
@[simp] theorem blkC_blocks6 (A B C D : Matrix (Fin 3) (Fin 3) K) : blkC (blocks6 A B C D) = C := by
  ext i j; simp only [blkC, Matrix.of_apply]; exact blocks6_apply_nc _ _ _ _ i j
@[simp] theorem blkD_blocks6 (A B C D : Matrix (Fin 3) (Fin 3) K) : blkD (blocks6 A B C D) = D := by
  ext i j; simp only [blkD, Matrix.of_apply]; exact blocks6_apply_nn _ _ _ _ i j

theorem blocks6_eta (M : Matrix (Fin 6) (Fin 6) K) :
    blocks6 (blkA M) (blkB M) (blkC M) (blkD M) = M := by
  ext i j
  rcases fin6_cases i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases fin6_cases j with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
  simp only [blocks6_apply_cc, blocks6_apply_cn, blocks6_apply_nc, blocks6_apply_nn, blkA, blkB, blkC, blkD,
    Matrix.of_apply]

theorem blocks6_ext {M N : Matrix (Fin 6) (Fin 6) K} (hA : blkA M = blkA N) (hB : blkB M = blkB N)
    (hC : blkC M = blkC N) (hD : blkD M = blkD N) : M = N := by
  rw [← blocks6_eta M, ← blocks6_eta N, hA, hB, hC, hD]

theorem blocks6_mul (A B C D A' B' C' D' : Matrix (Fin 3) (Fin 3) K) :
    blocks6 A B C D * blocks6 A' B' C' D' =
      blocks6 (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by
  unfold blocks6
  rw [← Matrix.fromBlocks_multiply]
  simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem blocks6_one : blocks6 (1 : Matrix (Fin 3) (Fin 3) K) 0 0 1 = 1 := by
  unfold blocks6
  rw [Matrix.fromBlocks_one]
  simp [Matrix.reindex_apply]

theorem blkA_mul (X Y : Matrix (Fin 6) (Fin 6) K) :
    blkA (X * Y) = blkA X * blkA Y + blkB X * blkC Y := by
  conv_lhs => rw [← blocks6_eta X, ← blocks6_eta Y, blocks6_mul]
  simp
theorem blkB_mul (X Y : Matrix (Fin 6) (Fin 6) K) :
    blkB (X * Y) = blkA X * blkB Y + blkB X * blkD Y := by
  conv_lhs => rw [← blocks6_eta X, ← blocks6_eta Y, blocks6_mul]
  simp
theorem blkC_mul (X Y : Matrix (Fin 6) (Fin 6) K) :
    blkC (X * Y) = blkC X * blkA Y + blkD X * blkC Y := by
  conv_lhs => rw [← blocks6_eta X, ← blocks6_eta Y, blocks6_mul]
  simp
theorem blkD_mul (X Y : Matrix (Fin 6) (Fin 6) K) :
    blkD (X * Y) = blkC X * blkB Y + blkD X * blkD Y := by
  conv_lhs => rw [← blocks6_eta X, ← blocks6_eta Y, blocks6_mul]
  simp

theorem blk_one : blkA (1 : Matrix (Fin 6) (Fin 6) K) = 1 ∧ blkB (1 : Matrix (Fin 6) (Fin 6) K) = 0 ∧
    blkC (1 : Matrix (Fin 6) (Fin 6) K) = 0 ∧ blkD (1 : Matrix (Fin 6) (Fin 6) K) = 1 := by
  rw [← blocks6_one]; simp

theorem adjN_blocks6 (σ : K →+* K) (A B C D : Matrix (Fin 3) (Fin 3) K) :
    adjN σ (blocks6 A B C D) = blocks6 (adjN σ A) (adjN σ C) (adjN σ B) (adjN σ D) := by
  ext i j
  rcases fin6_cases i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases fin6_cases j with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
  simp only [adjN, Matrix.transpose_apply, Matrix.map_apply, blocks6_apply_cc, blocks6_apply_cn,
    blocks6_apply_nc, blocks6_apply_nn]

end CFSG.LeanEval.Ore.SUn
