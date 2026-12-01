module

public import LeanEval.Ore.Lie.PSU.Small.Cell18

/-!
# `levElt` normalises the radicals, with the explicit action (even `n`)

`levElt l · [[1,X],[0,1]] · levElt l⁻¹ = [[1, l X (J l^† J)],[0,1]]`,
`levElt l · [[1,0],[Y,1]] · levElt l⁻¹ = [[1,0],[J (l^†)⁻¹ J Y l⁻¹, 1]]`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem rr_levElt_inv (l : GL (Fin m) K) :
    rr K m (((levElt σ m l)⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) =
      levBlkInv σ m l := by
  have : (((levElt σ m l)⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) =
    (rr K m).symm (levBlkInv σ m l) := rfl
  rw [this]; simp

theorem skew_iff (hσ : ∀ x, σ (σ x) = x) (X : Matrix (Fin m) (Fin m) K) :
    Jm K m * X + adjM σ X * Jm K m = 0 ↔ adjM σ X = -(Jm K m * X * Jm K m) := by
  have j := Jm_mul_Jm (K := K) m
  constructor
  · intro h
    have h' : adjM σ X * Jm K m = -(Jm K m * X) := eq_neg_of_add_eq_zero_right h
    calc adjM σ X = adjM σ X * (Jm K m * Jm K m) := by rw [j, Matrix.mul_one]
      _ = (adjM σ X * Jm K m) * Jm K m := by rw [Matrix.mul_assoc]
      _ = _ := by rw [h', Matrix.neg_mul]
  · intro h
    rw [h, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, j, Matrix.mul_one]; abel

theorem levElt_conj_U (hσ : ∀ x, σ (σ x) = x) (l : GL (Fin m) K) (x : GL (Fin (m + m)) K)
    (hx : x ∈ radU σ m) :
    levElt σ m l * x * (levElt σ m l)⁻¹ ∈ radU σ m ∧
    ∀ X, rr K m (x : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 X 0 1 →
      rr K m ((levElt σ m l * x * (levElt σ m l)⁻¹ : GL (Fin (m + m)) K) :
        Matrix (Fin (m + m)) (Fin (m + m)) K) =
      fromBlocks 1 ((l : Matrix (Fin m) (Fin m) K) * X *
        (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m)) 0 1 := by
  have key : ∀ X, rr K m (x : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 X 0 1 →
      rr K m ((levElt σ m l * x * (levElt σ m l)⁻¹ : GL (Fin (m + m)) K) :
        Matrix (Fin (m + m)) (Fin (m + m)) K) =
      fromBlocks 1 ((l : Matrix (Fin m) (Fin m) K) * X *
        (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m)) 0 1 := by
    intro X hX
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, rr_levElt, rr_levElt_inv, hX, levBlk,
      levBlkInv]
    have c1 : ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (l : Matrix (Fin m) (Fin m) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have j := Jm_mul_Jm (K := K) m
    have c2 : adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
        adjM σ (l : Matrix (Fin m) (Fin m) K) = 1 := by
      rw [← adjM_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, adjM_one]
    simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    · trivial
    · trivial
    · calc _ = Jm K m * (adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
          adjM σ (l : Matrix (Fin m) (Fin m) K)) * Jm K m := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j, Matrix.one_mul]
        _ = 1 := by rw [c2, Matrix.mul_one, j]
  refine ⟨?_, key⟩
  obtain ⟨X, hX, hxX⟩ := hx
  refine ⟨_, ?_, key X hxX⟩
  rw [skew_iff hσ] at hX ⊢
  have j := Jm_mul_Jm (K := K) m
  have jj : ∀ Z : Matrix (Fin m) (Fin m) K, Jm K m * (Jm K m * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, j, Matrix.one_mul]
  rw [adjM_mul, adjM_mul, adjM_mul, adjM_mul, adjM_Jm, adjM_adjM hσ, hX]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, jj, j, Matrix.mul_one]

end CFSG.LeanEval.Ore.SUn.Cell
