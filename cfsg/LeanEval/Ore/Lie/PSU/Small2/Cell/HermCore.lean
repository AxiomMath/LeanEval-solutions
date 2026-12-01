module

public import LeanEval.Ore.Lie.PSU.Small.Cell4

/-!
# Hermitian core of the `q = 2` cell adjustment (piece C1c)

For a nonzero Hermitian `T` over the field with 4 elements (`m ≥ 2`) there is a Hermitian `R` with
`1 + R T` invertible and `R T` not a scalar matrix.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2

open Matrix CFSG.LeanEval.Ore.SUn.Cell

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- the `m × 2` matrix with columns `e_k, e_j` -/
@[expose] def Acol (K : Type) [Field K] (k j : Fin m) : Matrix (Fin m) (Fin 2) K :=
  Matrix.of fun i a => if a = 0 then (if i = k then 1 else 0) else (if i = j then 1 else 0)

/-- `A R_B Aᵀ` -/
@[expose] def Rblk (k j : Fin m) (RB : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin m) (Fin m) K :=
  Acol K k j * RB * (Acol K k j)ᵀ

theorem adjM_Acol (k j : Fin m) : adjM σ (Acol K k j) = (Acol K k j)ᵀ := by
  ext a i
  simp only [adjM, Matrix.transpose_apply, Matrix.map_apply, Acol, Matrix.of_apply]
  split_ifs <;> simp

theorem adjM_Acol_t (k j : Fin m) : adjM σ (Acol K k j)ᵀ = Acol K k j := by
  ext i a
  simp only [adjM, Matrix.transpose_apply, Matrix.map_apply, Acol, Matrix.of_apply]
  split_ifs <;> simp

theorem Rblk_herm (hσ : ∀ x, σ (σ x) = x) (k j : Fin m) {RB : Matrix (Fin 2) (Fin 2) K}
    (h : adjM σ RB = RB) : adjM σ (Rblk k j RB) = Rblk k j RB := by
  unfold Rblk
  rw [adjM_mul, adjM_mul, adjM_Acol, adjM_Acol_t, h, Matrix.mul_assoc]

theorem det_Rblk (k j : Fin m) (RB : Matrix (Fin 2) (Fin 2) K) (T : Matrix (Fin m) (Fin m) K) :
    (1 + Rblk k j RB * T).det =
      (1 + RB * (!![T k k, T k j; T j k, T j j])).det := by
  have h1 : Rblk k j RB * T = Acol K k j * (RB * (Acol K k j)ᵀ * T) := by
    simp only [Rblk, Matrix.mul_assoc]
  have h2 : (Acol K k j)ᵀ * T * Acol K k j = !![T k k, T k j; T j k, T j j] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Acol, Matrix.mul_apply, Finset.sum_ite_eq, Finset.mul_sum, Finset.sum_mul]
  rw [h1, Matrix.det_one_add_mul_comm, ← h2]
  simp only [Matrix.mul_assoc]

theorem Rblk_mul_k {k j : Fin m} (hkj : k ≠ j) (RB : Matrix (Fin 2) (Fin 2) K) (T : Matrix (Fin m) (Fin m) K)
    (c : Fin m) : (Rblk k j RB * T) k c = RB 0 0 * T k c + RB 0 1 * T j c := by
  simp [Rblk, Acol, Matrix.mul_apply, Fin.sum_univ_two, hkj, hkj.symm, Finset.sum_ite_eq,
    Finset.sum_mul, Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem Rblk_mul_j {k j : Fin m} (hkj : k ≠ j) (RB : Matrix (Fin 2) (Fin 2) K) (T : Matrix (Fin m) (Fin m) K)
    (c : Fin m) : (Rblk k j RB * T) j c = RB 1 0 * T k c + RB 1 1 * T j c := by
  simp [Rblk, Acol, Matrix.mul_apply, Fin.sum_univ_two, hkj, hkj.symm, Finset.sum_ite_eq,
    Finset.sum_mul, Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end CFSG.LeanEval.Ore.SUn.Small2
