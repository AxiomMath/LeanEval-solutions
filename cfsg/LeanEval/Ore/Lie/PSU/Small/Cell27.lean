module

public import LeanEval.Ore.Lie.PSU.Small.Cell26

/-!
# Odd `n`: determinant of `levEltO`, the middle-row argument
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem det_levEltO (l : GL (Fin m) K) (d : Kˣ) :
    ((levEltO σ m l d : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K).det =
      (l : Matrix (Fin m) (Fin m) K).det * d * (σ (l : Matrix (Fin m) (Fin m) K).det)⁻¹ := by
  rw [← det_rrO, rrO_levEltO, levBlkO, det_fromBlocks_zero₁₂, lamBlk, det_fromBlocks_zero₁₂]
  have j := congrArg Matrix.det (Jm_mul_Jm (K := K) m)
  rw [det_mul, det_one] at j
  have hl : (((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).det =
      ((l : Matrix (Fin m) (Fin m) K).det)⁻¹ := by
    have := congrArg Matrix.det (show ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      (l : Matrix (Fin m) (Fin m) K) = 1 by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    rw [det_mul, det_one] at this
    exact eq_inv_of_mul_eq_one_left this
  have hs : (sc (d : K)).det = d := by simp [sc]
  rw [det_mul, det_mul, det_adjM, hl, map_inv₀, hs]
  calc _ = (l : Matrix (Fin m) (Fin m) K).det * (d : K) * ((Jm K m).det * (Jm K m).det) *
      (σ (l : Matrix (Fin m) (Fin m) K).det)⁻¹ := by ring
    _ = _ := by rw [j, mul_one]

theorem levEltO_mem_SUn_iff (hσ : ∀ x, σ (σ x) = x) (l : GL (Fin m) K) (d : Kˣ)
    (hd : (d : K) * σ d = 1) : levEltO σ m l d ∈ SUn σ (m + 1 + m) ↔
      (l : Matrix (Fin m) (Fin m) K).det * d = σ (l : Matrix (Fin m) (Fin m) K).det := by
  have hne : σ (l : Matrix (Fin m) (Fin m) K).det ≠ 0 := by
    rw [map_ne_zero]; exact (Matrix.isUnit_iff_isUnit_det _ |>.1 l.isUnit).ne_zero
  show levEltO σ m l d ∈ Un σ (m + 1 + m) ∧ _ ↔ _
  rw [det_levEltO]
  constructor
  · rintro ⟨-, h⟩; field_simp at h; exact h
  · intro h; exact ⟨levEltO_mem_Un hσ l d hd, by rw [h]; exact inv_mul_cancel₀ hne ▸ mul_inv_cancel₀ hne⟩

end CFSG.LeanEval.Ore.SUn.Cell
