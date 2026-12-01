module

public import LeanEval.Ore.Lie.PSU.Small.Cell15

/-!
# The Levi element `levElt σ m l` (even `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] (σ : K →+* K) (m : ℕ)

/-- block matrix of the Levi element -/
@[expose] def levBlk (l : GL (Fin m) K) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  fromBlocks (l : Matrix (Fin m) (Fin m) K) 0 0
    (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m)

/-- block matrix of the inverse Levi element -/
@[expose] def levBlkInv (l : GL (Fin m) K) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  fromBlocks ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) 0 0
    (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m)

theorem levBlk_mul (l : GL (Fin m) K) : levBlk σ m l * levBlkInv σ m l = 1 ∧
    levBlkInv σ m l * levBlk σ m l = 1 := by
  have a1 : adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      adjM σ (l : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← adjM_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, adjM_one]
  have a2 : adjM σ (l : Matrix (Fin m) (Fin m) K) *
      adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← adjM_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, adjM_one]
  have j := Jm_mul_Jm (K := K) m
  constructor
  · simp only [levBlk, levBlkInv, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [← fromBlocks_one]
    congr 1
    calc _ = Jm K m * (adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
          adjM σ (l : Matrix (Fin m) (Fin m) K)) * Jm K m := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j, Matrix.one_mul]
      _ = 1 := by rw [a1, Matrix.mul_one, j]
  · simp only [levBlk, levBlkInv, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [← fromBlocks_one]
    congr 1
    calc _ = Jm K m * (adjM σ (l : Matrix (Fin m) (Fin m) K) *
          adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) * Jm K m := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j, Matrix.one_mul]
      _ = 1 := by rw [a2, Matrix.mul_one, j]

/-- the Levi element `rr⁻¹ diag(l, J (l^†)⁻¹ J)` -/
@[expose] def levElt (l : GL (Fin m) K) : GL (Fin (m + m)) K :=
  ⟨(rr K m).symm (levBlk σ m l), (rr K m).symm (levBlkInv σ m l),
    by rw [← map_mul, (levBlk_mul σ m l).1, map_one],
    by rw [← map_mul, (levBlk_mul σ m l).2, map_one]⟩

theorem rr_levElt (l : GL (Fin m) K) :
    rr K m ((levElt σ m l : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) =
      levBlk σ m l := by
  simp [levElt]

end CFSG.LeanEval.Ore.SUn.Cell
