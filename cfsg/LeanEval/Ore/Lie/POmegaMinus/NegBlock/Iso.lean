module

public import LeanEval.Ore.Lie.POmegaMinus.NegBlock.Blocks

/-!
# `x` and `y` are isometries of `Q (k+k)`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {K : Type} [Field K] {b c d : K} {k : ℕ}

theorem Q_eq' (m : ℕ) (b c : K) (v : Idx m → K) :
    Q m K b c v = ∑ i, v (.inl i) * v (.inr (.inl i)) +
      (v (.inr (.inr 0)) ^ 2 + b * v (.inr (.inr 0)) * v (.inr (.inr 1)) +
        c * v (.inr (.inr 1)) ^ 2) := by
  unfold Q CFSG.MatrixModel.minusQuadCore
  ring

theorem xM_inl (v : Idx (k + k) → K) (i : Fin (k + k)) :
    (xM k b c d *ᵥ v) (.inl i) = sgn k i * v (.inl i) := by
  simp [xM, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply]

theorem xM_inr_inl (v : Idx (k + k) → K) (i : Fin (k + k)) :
    (xM k b c d *ᵥ v) (.inr (.inl i)) = sgn k i * v (.inr (.inl i)) := by
  simp [xM, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply]

theorem xM_mid0 (v : Idx (k + k) → K) :
    (xM k b c d *ᵥ v) (.inr (.inr 0)) =
      (-b / d) * v (.inr (.inr 0)) + (-2 * c / d) * v (.inr (.inr 1)) := by
  simp [xM, Rm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem xM_mid1 (v : Idx (k + k) → K) :
    (xM k b c d *ᵥ v) (.inr (.inr 1)) =
      (2 / d) * v (.inr (.inr 0)) + (b / d) * v (.inr (.inr 1)) := by
  simp [xM, Rm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem yM_inl (v : Idx (k + k) → K) (i : Fin (k + k)) :
    (yM k b *ᵥ v) (.inl i) = v (.inl (sig k i)) := by
  simp [yM, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, permMat]

theorem yM_inr_inl (v : Idx (k + k) → K) (i : Fin (k + k)) :
    (yM k b *ᵥ v) (.inr (.inl i)) = v (.inr (.inl (sig k i))) := by
  simp [yM, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, permMat]

theorem yM_mid0 (v : Idx (k + k) → K) :
    (yM k b *ᵥ v) (.inr (.inr 0)) = v (.inr (.inr 0)) + b * v (.inr (.inr 1)) := by
  simp [yM, rhm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem yM_mid1 (v : Idx (k + k) → K) :
    (yM k b *ᵥ v) (.inr (.inr 1)) = - v (.inr (.inr 1)) := by
  simp [yM, rhm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem Q_xM (hd : d ≠ 0) (hdd : d * d = 4 * c - b ^ 2) (v : Idx (k + k) → K) :
    Q (k + k) K b c (xM k b c d *ᵥ v) = Q (k + k) K b c v := by
  rw [Q_eq', Q_eq']
  simp only [xM_inl, xM_inr_inl, xM_mid0, xM_mid1]
  have hs : ∀ i, sgn (K := K) k i * v (.inl i) * (sgn k i * v (.inr (.inl i))) =
      v (.inl i) * v (.inr (.inl i)) := fun i => by
    have := sgn_mul_self (K := K) k i
    linear_combination (v (.inl i) * v (.inr (.inl i))) * this
  rw [Finset.sum_congr rfl (fun i _ => hs i)]
  congr 1
  set t0 := v (.inr (.inr 0))
  set t1 := v (.inr (.inr 1))
  have key : ((-b / d * t0 + -2 * c / d * t1) ^ 2 + b * (-b / d * t0 + -2 * c / d * t1) *
      (2 / d * t0 + b / d * t1) + c * (2 / d * t0 + b / d * t1) ^ 2) =
      (4 * c - b ^ 2) * (t0 ^ 2 + b * t0 * t1 + c * t1 ^ 2) / (d * d) := by
    field_simp
    ring
  rw [key, ← hdd]
  field_simp

theorem Q_yM (v : Idx (k + k) → K) : Q (k + k) K b c (yM k b *ᵥ v) = Q (k + k) K b c v := by
  rw [Q_eq', Q_eq']
  simp only [yM_inl, yM_inr_inl, yM_mid0, yM_mid1]
  have hperm : ∑ i : Fin (k + k), v (.inl (sig k i)) * v (.inr (.inl (sig k i))) =
      ∑ i : Fin (k + k), v (.inl i) * v (.inr (.inl i)) :=
    Equiv.sum_comp (Function.Involutive.toPerm (sig k) (sig_sig k))
      (fun i => v (.inl i) * v (.inr (.inl i)))
  rw [hperm]
  congr 1
  ring

end CFSG.LeanEval.Ore.OmegaMinus
