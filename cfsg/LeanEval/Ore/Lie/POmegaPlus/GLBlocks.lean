module

public import LeanEval.Ore.Lie.POmegaPlus.Blocks

/-!
# `GL` elements built from blocks
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- The unipotent `fromBlocks 1 B 0 1` as a `GL` element. -/
@[expose] def rU (B : Matrix (Fin n) (Fin n) K) : GL (Fin n ⊕ Fin n) K :=
  ⟨fromBlocks 1 B 0 1, fromBlocks 1 (-B) 0 1, by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩

theorem rU_val (B : Matrix (Fin n) (Fin n) K) :
    ((rU B : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = fromBlocks 1 B 0 1 := rfl

theorem rU_mem {B : Matrix (Fin n) (Fin n) K} (hB : Alt B) :
    rU B ∈ isoGrp (StatedQuadPlus n K) := by
  rw [mem_isoGrp_iff]
  rw [rU_val, iso_fromBlocks_iff]
  intro x y
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, zero_add]
  rw [add_dotProduct, dotProduct_comm (B *ᵥ y) y, hB y, add_zero]

/-- The Levi element `diag((P⁻¹)ᵀ, P)`. -/
@[expose] def bd (P : (Matrix (Fin n) (Fin n) K)ˣ) : GL (Fin n ⊕ Fin n) K :=
  ⟨fromBlocks ((↑P⁻¹ : Matrix (Fin n) (Fin n) K))ᵀ 0 0 (P : Matrix (Fin n) (Fin n) K),
    fromBlocks (P : Matrix (Fin n) (Fin n) K)ᵀ 0 0 (↑P⁻¹ : Matrix (Fin n) (Fin n) K),
    by
      rw [fromBlocks_multiply]
      simp [← Matrix.transpose_mul],
    by
      rw [fromBlocks_multiply]
      simp [← Matrix.transpose_mul]⟩

theorem bd_val (P : (Matrix (Fin n) (Fin n) K)ˣ) :
    ((bd P : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      fromBlocks ((↑P⁻¹ : Matrix (Fin n) (Fin n) K))ᵀ 0 0 (P : Matrix (Fin n) (Fin n) K) := rfl

theorem bd_inv_val (P : (Matrix (Fin n) (Fin n) K)ˣ) :
    (((bd P)⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      fromBlocks (P : Matrix (Fin n) (Fin n) K)ᵀ 0 0 (↑P⁻¹ : Matrix (Fin n) (Fin n) K) := rfl

theorem bd_mem (P : (Matrix (Fin n) (Fin n) K)ˣ) :
    bd P ∈ isoGrp (StatedQuadPlus n K) := by
  rw [mem_isoGrp_iff, bd_val, iso_fromBlocks_iff]
  intro x y
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  rw [mulVec_dotProduct', Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    Units.inv_mul, Matrix.one_mulVec]

/-- Bottom-right block of `bd X * M * (bd Y)⁻¹`. -/
theorem toBlocks₂₂_bd_mul_inv (X Y : (Matrix (Fin n) (Fin n) K)ˣ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    toBlocks₂₂ (((bd X : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K) * M *
      (((bd Y)⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K)) =
      (X : Matrix _ _ K) * toBlocks₂₂ M * (↑Y⁻¹ : Matrix _ _ K) := by
  rw [bd_val, bd_inv_val]
  conv_lhs => rw [← fromBlocks_toBlocks M]
  simp [fromBlocks_multiply]

/-- Bottom-right block of `(bd X)⁻¹ * M * bd Y`. -/
theorem toBlocks₂₂_bd_inv_mul (X Y : (Matrix (Fin n) (Fin n) K)ˣ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    toBlocks₂₂ ((((bd X)⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K) * M *
      ((bd Y : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K)) =
      (↑X⁻¹ : Matrix _ _ K) * toBlocks₂₂ M * (Y : Matrix _ _ K) := by
  rw [bd_val, bd_inv_val]
  conv_lhs => rw [← fromBlocks_toBlocks M]
  simp [fromBlocks_multiply]

end CFSG.LeanEval.Ore
