module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.CoreOdd

/-!
# Leaf (II) wrapper: `odd_nonscalar` from the `Y ≠ 0` core (odd `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- conjugation by `radUO` multiplies the lower-left block on the right by an invertible matrix -/
theorem C_ne_conj_radUO {c g : GL (Fin (m + 1 + m)) K} (hc : c ∈ radUO σ m)
    (hC : toBlocks₂₁ (rrO K m g.val) ≠ 0) :
    toBlocks₂₁ (rrO K m ((c * g * c⁻¹ : GL (Fin (m + 1 + m)) K) :
      Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) ≠ 0 := by
  obtain ⟨-, u, X, hcX⟩ := hc
  obtain ⟨A, B, C, D, hG⟩ : ∃ A B C D, rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
      fromBlocks A B C D := ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  obtain ⟨N11, N12, N21, N22, hN⟩ : ∃ N11 N12 N21 N22,
      rrO K m ((c⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
      fromBlocks N11 N12 N21 N22 := ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have h2 : rrO K m ((c⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) *
      rrO K m (c : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have h1 : rrO K m (c : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) *
      rrO K m ((c⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [hcX, hN, ← fromBlocks_one] at h1
  rw [hcX, hN, ← fromBlocks_one] at h2
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, zero_add,
    add_zero, fromBlocks_inj] at h1 h2
  obtain ⟨-, -, h1c, h1d⟩ := h1
  obtain ⟨h2a, -, -, -⟩ := h2
  intro h0
  apply hC
  rw [hG]
  have e : toBlocks₂₁ (rrO K m ((c * g * c⁻¹ : GL (Fin (m + 1 + m)) K) :
      Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) = C * N11 := by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hcX, hN, hG]
    simp [fromBlocks_multiply, h1c, h1d]
  rw [e] at h0
  rw [toBlocks_fromBlocks₂₁]
  calc C = C * (N11 * fromBlocks 1 u 0 1) := by rw [h2a, Matrix.mul_one]
    _ = (C * N11) * fromBlocks 1 u 0 1 := (Matrix.mul_assoc C N11 _).symm
    _ = 0 := by rw [h0]; exact Matrix.zero_mul _

end CFSG.LeanEval.Ore.SUn.Cell
