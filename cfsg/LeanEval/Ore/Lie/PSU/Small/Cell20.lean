module

public import LeanEval.Ore.Lie.PSU.Small.Cell19

/-!
# `levElt` normalises the lower radical (even `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem levElt_conj_V (hσ : ∀ x, σ (σ x) = x) (l : GL (Fin m) K) (x : GL (Fin (m + m)) K)
    (hx : x ∈ radV σ m) :
    levElt σ m l * x * (levElt σ m l)⁻¹ ∈ radV σ m ∧
    ∀ Y, rr K m (x : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 Y 1 →
      rr K m ((levElt σ m l * x * (levElt σ m l)⁻¹ : GL (Fin (m + m)) K) :
        Matrix (Fin (m + m)) (Fin (m + m)) K) =
      fromBlocks 1 0 ((Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) *
        Y * ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) 1 := by
  have j := Jm_mul_Jm (K := K) m
  have c1 : ((l : Matrix (Fin m) (Fin m) K)) * ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have c2 : adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      adjM σ (l : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← adjM_mul, c1, adjM_one]
  have key : ∀ Y, rr K m (x : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 Y 1 →
      rr K m ((levElt σ m l * x * (levElt σ m l)⁻¹ : GL (Fin (m + m)) K) :
        Matrix (Fin (m + m)) (Fin (m + m)) K) =
      fromBlocks 1 0 ((Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) *
        Y * ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) 1 := by
    intro Y hY
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, rr_levElt, rr_levElt_inv, hY, levBlk,
      levBlkInv]
    simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add, fromBlocks_inj]
    refine ⟨c1, trivial, ?_, ?_⟩
    · simp only [Matrix.mul_assoc]
    · calc _ = Jm K m * (adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
            adjM σ (l : Matrix (Fin m) (Fin m) K)) * Jm K m := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j,
                Matrix.one_mul]
        _ = 1 := by rw [c2, Matrix.mul_one, j]
  refine ⟨?_, key⟩
  obtain ⟨Y, hY, hxY⟩ := hx
  refine ⟨_, ?_, key Y hxY⟩
  rw [skew_iff hσ] at hY ⊢
  have jj : ∀ Z : Matrix (Fin m) (Fin m) K, Jm K m * (Jm K m * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, j, Matrix.one_mul]
  simp only [adjM_mul, adjM_Jm, adjM_adjM hσ, hY]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, jj, j, Matrix.mul_one]

end CFSG.LeanEval.Ore.SUn.Cell
