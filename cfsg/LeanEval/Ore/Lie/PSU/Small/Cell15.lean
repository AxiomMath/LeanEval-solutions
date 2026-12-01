module

public import LeanEval.Ore.Lie.PSU.Small.Cell14

/-!
# Unipotent radicals and Levi elements of `SU_{m+m}(σ)` as group elements (even `n`)

`radU σ m` / `radV σ m` : block upper / lower unipotent elements `[[1,X],[0,1]]`, `[[1,0],[Y,1]]`
with `J X + X^† J = 0` (resp. `J Y + Y^† J = 0`), and `levElt σ m l` = `rr⁻¹ diag(l, J (l^†)⁻¹ J)`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] (σ : K →+* K) (m : ℕ)

theorem skewcond_add {X Y : Matrix (Fin m) (Fin m) K}
    (hX : Jm K m * X + adjM σ X * Jm K m = 0) (hY : Jm K m * Y + adjM σ Y * Jm K m = 0) :
    Jm K m * (X + Y) + adjM σ (X + Y) * Jm K m = 0 := by
  have : Jm K m * (X + Y) + adjM σ (X + Y) * Jm K m =
      (Jm K m * X + adjM σ X * Jm K m) + (Jm K m * Y + adjM σ Y * Jm K m) := by
    rw [adjM_add]; simp only [Matrix.mul_add, Matrix.add_mul]; abel
  rw [this, hX, hY, add_zero]

theorem skewcond_neg {X : Matrix (Fin m) (Fin m) K}
    (hX : Jm K m * X + adjM σ X * Jm K m = 0) :
    Jm K m * (-X) + adjM σ (-X) * Jm K m = 0 := by
  have : Jm K m * (-X) + adjM σ (-X) * Jm K m = -(Jm K m * X + adjM σ X * Jm K m) := by
    rw [adjM_neg]; simp only [Matrix.mul_neg, Matrix.neg_mul]; abel
  rw [this, hX, neg_zero]

/-- the upper unipotent radical -/
@[expose] def radU : Subgroup (GL (Fin (m + m)) K) where
  carrier := {g | ∃ X : Matrix (Fin m) (Fin m) K, Jm K m * X + adjM σ X * Jm K m = 0 ∧
    rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 X 0 1}
  one_mem' := ⟨0, by simp [adjM_zero], by simp⟩
  mul_mem' := by
    rintro g h ⟨X, hX, hgX⟩ ⟨Y, hY, hhY⟩
    refine ⟨X + Y, skewcond_add σ m hX hY, ?_⟩
    rw [Units.val_mul, map_mul, hgX, hhY]; simp [fromBlocks_multiply, add_comm]
  inv_mem' := by
    rintro g ⟨X, hX, hgX⟩
    refine ⟨-X, skewcond_neg σ m hX, ?_⟩
    have h : rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K) *
        rr K m ((g⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have h' : (fromBlocks 1 (-X) 0 1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *
        rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K) = 1 := by
      rw [hgX]; simp [fromBlocks_multiply]
    calc rr K m ((g⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K)
        = (fromBlocks 1 (-X) 0 1 * rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K)) *
          rr K m ((g⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) := by
          rw [h', Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

/-- the lower unipotent radical -/
@[expose] def radV : Subgroup (GL (Fin (m + m)) K) where
  carrier := {g | ∃ Y : Matrix (Fin m) (Fin m) K, Jm K m * Y + adjM σ Y * Jm K m = 0 ∧
    rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 Y 1}
  one_mem' := ⟨0, by simp [adjM_zero], by simp⟩
  mul_mem' := by
    rintro g h ⟨X, hX, hgX⟩ ⟨Y, hY, hhY⟩
    refine ⟨X + Y, skewcond_add σ m hX hY, ?_⟩
    rw [Units.val_mul, map_mul, hgX, hhY]; simp [fromBlocks_multiply, add_comm]
  inv_mem' := by
    rintro g ⟨X, hX, hgX⟩
    refine ⟨-X, skewcond_neg σ m hX, ?_⟩
    have h : rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K) *
        rr K m ((g⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have h' : (fromBlocks 1 0 (-X) 1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *
        rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K) = 1 := by
      rw [hgX]; simp [fromBlocks_multiply]
    calc rr K m ((g⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K)
        = (fromBlocks 1 0 (-X) 1 * rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K)) *
          rr K m ((g⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) := by
          rw [h', Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

end CFSG.LeanEval.Ore.SUn.Cell
