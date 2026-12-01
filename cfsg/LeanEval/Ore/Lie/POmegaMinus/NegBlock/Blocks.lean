module

public import LeanEval.Ore.Lie.POmegaMinus.NegBlock.Matrices

/-!
# Block matrices `x`, `y` on `Idx (k+k)`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {K : Type} [Field K] {b c d : K} {k : ℕ}

/-- `x = diag(s) ⊕ diag(s) ⊕ R`. -/
@[expose] def xM (k : ℕ) (b c d : K) : Matrix (Idx (k + k)) (Idx (k + k)) K :=
  fromBlocks (diagonal (sgn k)) 0 0 (fromBlocks (diagonal (sgn k)) 0 0 (Rm b c d))

/-- `y = P ⊕ P ⊕ ρ`. -/
@[expose] def yM (k : ℕ) (b : K) : Matrix (Idx (k + k)) (Idx (k + k)) K :=
  fromBlocks (permMat (sig k)) 0 0 (fromBlocks (permMat (sig k)) 0 0 (rhm b))

theorem sig_inv (k : ℕ) : ∀ j, sig k (sig k j) = j := sig_sig k

theorem yM_sq : yM k b * yM k b = (1 : Matrix (Idx (k + k)) (Idx (k + k)) K) := by
  simp [yM, fromBlocks_multiply, permMat_mul_self (sig_sig k), rhm_sq, ← fromBlocks_one]

theorem perm_diag (k : ℕ) :
    (permMat (sig k) : Matrix (Fin (k + k)) (Fin (k + k)) K) * diagonal (sgn k) =
      -(diagonal (sgn k) * permMat (sig k)) := by
  have h := permMat_mul_diag_mul (K := K) (sig_sig k) (sgn k)
  have hP : (permMat (sig k) : Matrix (Fin (k + k)) (Fin (k + k)) K) * permMat (sig k) = 1 :=
    permMat_mul_self (sig_sig k)
  have h2 : diagonal (fun i => sgn (K := K) k (sig k i)) = -diagonal (sgn k) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij, sgn_sig]
  rw [h2] at h
  calc (permMat (sig k) : Matrix (Fin (k + k)) (Fin (k + k)) K) * diagonal (sgn k)
      = (permMat (sig k) * diagonal (sgn k) * permMat (sig k)) * permMat (sig k) := by
        rw [mul_assoc _ _ (permMat (sig k)), hP, mul_one]
    _ = -(diagonal (sgn k) * permMat (sig k)) := by rw [h, Matrix.neg_mul]

theorem yM_xM (hd : d ≠ 0) : yM k b * xM k b c d = -(xM k b c d * yM k b) := by
  simp [yM, xM, fromBlocks_multiply, perm_diag, rhm_Rm hd]
  simp [fromBlocks_neg]

theorem det_xM (hd : d ≠ 0) (hdd : d * d = 4 * c - b ^ 2) : (xM k b c d).det = 1 := by
  rw [xM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, det_Rm hd hdd,
    Matrix.det_diagonal]
  rw [mul_one, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => sgn_mul_self k j

theorem det_yM : (yM k b).det = (-1 : K) := by
  have hP : (permMat (sig k) : Matrix (Fin (k + k)) (Fin (k + k)) K).det *
      (permMat (sig k) : Matrix (Fin (k + k)) (Fin (k + k)) K).det = 1 := by
    rw [← Matrix.det_mul, permMat_mul_self (sig_sig k), Matrix.det_one]
  rw [yM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, det_rhm]
  linear_combination (-1 : K) * hP

end CFSG.LeanEval.Ore.OmegaMinus
