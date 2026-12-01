module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.Struct

/-!
# Conjugation by an upper Heisenberg element: the `W'`-corner (odd `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- inverse of `upB` -/
theorem upB_inv (u : Matrix (Fin m) (Fin 1) K) (X1 : Matrix (Fin m) (Fin m) K)
    (X2 : Matrix (Fin 1) (Fin m) K) :
    upB u X1 X2 * upB (-u) (-X1 + u * X2) (-X2) = 1 ∧
    upB (-u) (-X1 + u * X2) (-X2) * upB u X1 X2 = 1 := by
  have e1 : (fromBlocks 1 u 0 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
      fromBlocks 1 (-u) 0 1 = 1 := by
    simp [fromBlocks_multiply, fromBlocks_one]
  have e2 : (fromBlocks 1 (-u) 0 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
      fromBlocks 1 u 0 1 = 1 := by
    simp [fromBlocks_multiply, fromBlocks_one]
  constructor
  · simp only [upB, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, Matrix.one_mul, e1]
    rw [fB_fromRows', ← fromRows_add']
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_neg, Matrix.mul_one, neg_neg]
    have h0 : (-X1 + u * X2).fromRows 0 + (-(u * X2)).fromRows (-X2) + X1.fromRows X2 =
        (0 : Matrix (Fin m ⊕ Fin 1) (Fin m) K) := by
      ext (i | i) j <;> simp <;> ring
    rw [h0]; simp [fromBlocks_one]
  · simp only [upB, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, Matrix.one_mul, e2]
    rw [fB_fromRows', ← fromRows_add']
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_neg, Matrix.mul_one, neg_neg]
    have h0 : X1.fromRows 0 + (-u * X2).fromRows X2 + (-X1 + u * X2).fromRows (-X2) =
        (0 : Matrix (Fin m ⊕ Fin 1) (Fin m) K) := by
      ext (i | i) j <;> simp <;> ring
    rw [h0]; simp [fromBlocks_one]

/-- every admissible `(u, X)` is realised by an element of `radUO`, with its inverse -/
theorem exists_radUO (hσ : ∀ x, σ (σ x) = x) (u : Matrix (Fin m) (Fin 1) K)
    (X1 : Matrix (Fin m) (Fin m) K) (X2 : Matrix (Fin 1) (Fin m) K)
    (hX2 : X2 = -(adjM σ u * Jm K m))
    (hX1 : Jm K m * X1 + adjM σ (Jm K m * X1) + (Jm K m * u) * adjM σ (Jm K m * u) = 0) :
    ∃ c ∈ radUO σ m, rrO K m (c : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = upB u X1 X2 ∧
      rrO K m ((c⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
        upB (-u) (-X1 + u * X2) (-X2) := by
  obtain ⟨h1, h2⟩ := upB_inv u X1 X2
  set c : GL (Fin (m + 1 + m)) K := glOfBlkO m (upB u X1 X2) (upB (-u) (-X1 + u * X2) (-X2)) h1 h2
    with hc
  have hrr : rrO K m (c : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = upB u X1 X2 :=
    rrO_glOfBlkO _ _ _ _
  have hUn : c ∈ Un σ (m + 1 + m) := by
    rw [memO_Un_iff, hrr]
    exact (upB_unitary_iff hσ u X1 X2).2 ⟨hX2, hX1⟩
  refine ⟨c, ⟨hUn, u, fromRows X1 X2, hrr⟩, hrr, rrO_inv c _ hrr _ h1⟩

/-- the `W'`-corner after conjugating by an upper element -/
theorem corner_upB {A : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K}
    {B : Matrix (Fin m ⊕ Fin 1) (Fin m) K} {C : Matrix (Fin m) (Fin m ⊕ Fin 1) K}
    {D : Matrix (Fin m) (Fin m) K} (u u' : Matrix (Fin m) (Fin 1) K)
    (X1 X1' : Matrix (Fin m) (Fin m) K) (X2 X2' : Matrix (Fin 1) (Fin m) K) :
    toBlocks₂₂ (upB u X1 X2 * fromBlocks A B C D * upB u' X1' X2') = D + C * fromRows X1' X2' := by
  simp [upB, fromBlocks_multiply, add_comm]

end CFSG.LeanEval.Ore.SUn.Cell
