module

public import LeanEval.Ore.Lie.PSU.Small.Cell17

/-!
# `levElt` is unitary; its determinant (even `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem levElt_mem_Un (hσ : ∀ x, σ (σ x) = x) (l : GL (Fin m) K) : levElt σ m l ∈ Un σ (m + m) := by
  rw [mem_Un_iff, rr_levElt]
  have j := Jm_mul_Jm (K := K) m
  have c1 : ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (l : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have c2 : adjM σ (l : Matrix (Fin m) (Fin m) K) *
      adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← adjM_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, adjM_one]
  simp only [levBlk, Jb, adjM_fromBlocks, adjM_zero, adjM_mul, adjM_Jm, adjM_adjM hσ,
    fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromBlocks_inj]
  refine ⟨trivial, ?_, ?_, trivial⟩
  · calc _ = adjM σ (l : Matrix (Fin m) (Fin m) K) * (Jm K m * Jm K m) *
          adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [j, Matrix.mul_one, c2, Matrix.one_mul]
  · calc _ = Jm K m * ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (Jm K m * Jm K m) *
          (l : Matrix (Fin m) (Fin m) K) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [j, Matrix.mul_one, Matrix.mul_assoc, c1, Matrix.mul_one]

theorem det_adjM {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) :
    (adjM σ M).det = σ M.det := by
  simp [adjM, Matrix.det_transpose, RingHom.map_det]

theorem det_levElt (l : GL (Fin m) K) :
    ((levElt σ m l : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K).det =
      (l : Matrix (Fin m) (Fin m) K).det * (σ (l : Matrix (Fin m) (Fin m) K).det)⁻¹ := by
  rw [← det_rr, rr_levElt, levBlk, det_fromBlocks_zero₁₂]
  have j := congrArg Matrix.det (Jm_mul_Jm (K := K) m)
  rw [det_mul, det_one] at j
  have hl : (((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).det =
      ((l : Matrix (Fin m) (Fin m) K).det)⁻¹ := by
    have := congrArg Matrix.det (show ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      (l : Matrix (Fin m) (Fin m) K) = 1 by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    rw [det_mul, det_one] at this
    exact eq_inv_of_mul_eq_one_left this
  rw [det_mul, det_mul, det_adjM, hl, map_inv₀]
  have : (Jm K m).det * (Jm K m).det = 1 := j
  calc _ = (l : Matrix (Fin m) (Fin m) K).det * ((Jm K m).det * (Jm K m).det) *
      (σ (l : Matrix (Fin m) (Fin m) K).det)⁻¹ := by ring
    _ = _ := by rw [this, mul_one]

theorem levElt_mem_SUn_iff (hσ : ∀ x, σ (σ x) = x) (l : GL (Fin m) K) :
    levElt σ m l ∈ SUn σ (m + m) ↔
      (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det := by
  have hne : σ (l : Matrix (Fin m) (Fin m) K).det ≠ 0 := by
    rw [map_ne_zero]; exact (Matrix.isUnit_iff_isUnit_det _ |>.1 l.isUnit).ne_zero
  show levElt σ m l ∈ Un σ (m + m) ∧ _ ↔ _
  rw [det_levElt]
  constructor
  · rintro ⟨-, h⟩; field_simp at h; exact h
  · intro h; exact ⟨levElt_mem_Un hσ l, by rw [← h]; exact mul_inv_cancel₀ (h ▸ hne)⟩

end CFSG.LeanEval.Ore.SUn.Cell
