module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Bits4

/-!
# Glue, part A: no `X` blocks for invertible matrices
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.MatCover4

namespace CFSG.LeanEval.Ore.ExcResidue

lemma cmE4_X_pow_last (f : GF4[X]) (e i j : ℕ) (hf : f = X ^ e) (hi : i < e) (hj : j + 1 = e) :
    cmE4 f.natDegree f.coeff i j = 0 := by
  subst hf
  have hd : (X ^ e : GF4[X]).natDegree = e := natDegree_X_pow e
  have hc : (X ^ e : GF4[X]).coeff i = 0 := by
    rw [coeff_X_pow]; simp [Nat.ne_of_lt hi]
  have h1 : ¬ i = j + 1 := by omega
  have h2 : ¬ i = e := by omega
  simp [cmE4, hd, hj, hc, h1, h2]

lemma det_zero_of_X_block4 {n r : ℕ} (p : Fin r → GF4[X]) (e : Fin r → ℕ)
    (σ : Fin n ≃ Σ i, Fin ((p i) ^ (e i)).natDegree) (he : ∀ i, 0 < e i) (j0 : Fin r)
    (hX : p j0 = X) :
    ((Matrix.blockDiagonal' fun i => compMat ((p i) ^ (e i))).submatrix σ σ).det = 0 := by
  have hnd : ((p j0) ^ (e j0)).natDegree = e j0 := by rw [hX]; exact natDegree_X_pow _
  let last : Fin ((p j0) ^ (e j0)).natDegree := ⟨e j0 - 1, by have := he j0; omega⟩
  apply Matrix.det_eq_zero_of_column_eq_zero (σ.symm ⟨j0, last⟩)
  intro x
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  obtain ⟨j', a⟩ := σ x
  by_cases hj : j' = j0
  · subst hj
    rw [Matrix.blockDiagonal'_apply_eq, compMat_eq_cmE4]
    refine cmE4_X_pow_last _ (e j') a (last : ℕ) (by rw [hX]) (by have := a.isLt; omega) ?_
    have := he j'; simp [last]; omega
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj]

end CFSG.LeanEval.Ore.ExcResidue
