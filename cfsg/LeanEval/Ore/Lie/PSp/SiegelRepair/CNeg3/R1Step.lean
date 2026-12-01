module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move

/-!
# The `low(C₀)` conjugate as a matrix, with its lower-left block
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma block21_low_move (C B C₀ : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) :
    (spLow C₀ * (spLow C * spLev A * spUp B) * spLow (-C₀)).toBlocks₂₁ =
      (C + C₀) * ((A : Matrix (Fin n) (Fin n) K) * (1 - B * C₀)) -
        ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * C₀ := by
  simp only [spUp, spLow, spLev, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁]
  simp [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, sub_eq_add_neg]
  abel

/-- The conjugate by `low(C₀)·k₀` of `g`, as a matrix. -/
lemma conj_low_mat [Finite K] (g : GL (Fin n ⊕ Fin n) K) (k0 : StatedSp n K) (C B : Matrix (Fin n) (Fin n) K)
    (A : GL (Fin n) K)
    (hform : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = spLow C * spLev A * spUp B)
    (C₀ : Matrix (Fin n) (Fin n) K) (hC₀ : C₀ᵀ = C₀) :
    ((((spGL (uL C₀) (isSp_uL hC₀) * k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      (((spGL (uL C₀) (isSp_uL hC₀) * k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K))⁻¹ :
        GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      spLow C₀ * (spLow C * spLev A * spUp B) * spLow (-C₀) := by
  rw [conj_coe, Units.val_mul, Units.val_mul, hform]
  have : (((spGL (uL C₀) (isSp_uL hC₀) : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ :
      GL (Fin n ⊕ Fin n) K) = ((spGL (uL (-C₀)) (isSp_uL (by simp [hC₀])) : StatedSp n K) :
      GL (Fin n ⊕ Fin n) K) := by
    have := congrArg (fun x : StatedSp n K => (x : GL (Fin n ⊕ Fin n) K)) (spGL_uL_inv hC₀)
    simpa using this
  rw [this]
  rfl

lemma blk21_cell (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) :
    (spLow C * spLev A * spUp B).toBlocks₂₁ = C * (A : Matrix (Fin n) (Fin n) K) := by
  simp only [spUp, spLow, spLev, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁]
  simp

lemma blk21_smul (d : K) (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    (d • X).toBlocks₂₁ = d • X.toBlocks₂₁ := by
  ext i j; simp [Matrix.toBlocks₂₁]

end CFSG.LeanEval.Ore
