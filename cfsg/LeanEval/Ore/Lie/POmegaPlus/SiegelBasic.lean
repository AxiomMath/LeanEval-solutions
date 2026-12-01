module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Lie.POmegaPlus.Blocks

/-!
# Siegel parabolic elements of `GL (Fin n ⊕ Fin n) K`: `upGL B`, `lowGL C`, `levGL P`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `fromBlocks 1 B 0 1`. -/
@[expose] def upGL (B : Matrix (Fin n) (Fin n) K) : GL (Fin n ⊕ Fin n) K :=
  ⟨fromBlocks 1 B 0 1, fromBlocks 1 (-B) 0 1, by simp [fromBlocks_multiply],
    by simp [fromBlocks_multiply]⟩

/-- `fromBlocks 1 0 C 1`. -/
@[expose] def lowGL (C : Matrix (Fin n) (Fin n) K) : GL (Fin n ⊕ Fin n) K :=
  ⟨fromBlocks 1 0 C 1, fromBlocks 1 0 (-C) 1, by simp [fromBlocks_multiply],
    by simp [fromBlocks_multiply]⟩

theorem lev_aux1 (P : GL (Fin n) K) :
    fromBlocks ((P⁻¹ : GL (Fin n) K).1)ᵀ 0 0 P.1 * fromBlocks (P.1)ᵀ 0 0 ((P⁻¹ : GL (Fin n) K).1) =
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
  rw [fromBlocks_multiply]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  exact fromBlocks_one

theorem lev_aux2 (P : GL (Fin n) K) :
    fromBlocks (P.1)ᵀ 0 0 ((P⁻¹ : GL (Fin n) K).1) * fromBlocks ((P⁻¹ : GL (Fin n) K).1)ᵀ 0 0 P.1 =
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
  rw [fromBlocks_multiply]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  exact fromBlocks_one

/-- Siegel Levi element `fromBlocks (P⁻¹)ᵀ 0 0 P`. -/
@[expose] def levGL (P : GL (Fin n) K) : GL (Fin n ⊕ Fin n) K :=
  ⟨fromBlocks ((P⁻¹ : GL (Fin n) K).1)ᵀ 0 0 P.1, fromBlocks (P.1)ᵀ 0 0 ((P⁻¹ : GL (Fin n) K).1),
    lev_aux1 P, lev_aux2 P⟩

theorem upGL_val (B : Matrix (Fin n) (Fin n) K) :
    ((upGL B : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = fromBlocks 1 B 0 1 := rfl
theorem lowGL_val (C : Matrix (Fin n) (Fin n) K) :
    ((lowGL C : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = fromBlocks 1 0 C 1 := rfl
theorem levGL_val (P : GL (Fin n) K) :
    ((levGL P : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      fromBlocks ((P⁻¹ : GL (Fin n) K).1)ᵀ 0 0 P.1 := rfl

theorem upGL_mul (B B' : Matrix (Fin n) (Fin n) K) : upGL B * upGL B' = upGL (B + B') := by
  ext1; simp [upGL_val, fromBlocks_multiply]
  rw [add_comm]

theorem lowGL_mul (C C' : Matrix (Fin n) (Fin n) K) : lowGL C * lowGL C' = lowGL (C + C') := by
  ext1; simp [lowGL_val, fromBlocks_multiply]

theorem upGL_zero : (upGL (0 : Matrix (Fin n) (Fin n) K)) = 1 := by
  ext1; simp [upGL_val]

theorem lowGL_zero : (lowGL (0 : Matrix (Fin n) (Fin n) K)) = 1 := by
  ext1; simp [lowGL_val]

theorem upGL_inv (B : Matrix (Fin n) (Fin n) K) : (upGL B)⁻¹ = upGL (-B) := by
  rw [inv_eq_iff_mul_eq_one, upGL_mul, add_neg_cancel, upGL_zero]

theorem lowGL_inv (B : Matrix (Fin n) (Fin n) K) : (lowGL B)⁻¹ = lowGL (-B) := by
  rw [inv_eq_iff_mul_eq_one, lowGL_mul, add_neg_cancel, lowGL_zero]

theorem levGL_mul (P Q : GL (Fin n) K) : levGL (P * Q) = levGL P * levGL Q := by
  ext1
  simp only [levGL_val, Units.val_mul, fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add,
    ]
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

theorem levGL_one : levGL (1 : GL (Fin n) K) = 1 := by
  ext1; simp [levGL_val]

theorem levGL_inv (P : GL (Fin n) K) : (levGL P)⁻¹ = levGL P⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← levGL_mul, mul_inv_cancel, levGL_one]

/-- `Lev(P) · up(B) = up(P⁻ᵀ B P⁻¹) · Lev(P)`. -/
theorem levGL_mul_upGL (P : GL (Fin n) K) (B : Matrix (Fin n) (Fin n) K) :
    levGL P * upGL B =
      upGL (((P⁻¹ : GL (Fin n) K).1)ᵀ * B * (P⁻¹ : GL (Fin n) K).1) * levGL P := by
  ext1
  simp only [levGL_val, upGL_val, Units.val_mul, fromBlocks_multiply, mul_zero, zero_mul, add_zero,
    zero_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc _ _ P.1, Matrix.mul_assoc _ (P⁻¹ : GL (Fin n) K).1 P.1, Units.inv_mul,
    Matrix.mul_one]

/-- `Lev(P) · low(C) = low(P C Pᵀ) · Lev(P)`. -/
theorem levGL_mul_lowGL (P : GL (Fin n) K) (C : Matrix (Fin n) (Fin n) K) :
    levGL P * lowGL C = lowGL (P.1 * C * P.1ᵀ) * levGL P := by
  ext1
  simp only [levGL_val, lowGL_val, Units.val_mul, fromBlocks_multiply, mul_zero, zero_mul, add_zero,
    zero_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  congr 1
  rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, Matrix.mul_one]

end CFSG.LeanEval.Ore
