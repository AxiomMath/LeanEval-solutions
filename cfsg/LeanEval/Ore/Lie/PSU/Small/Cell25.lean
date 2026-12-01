module

public import LeanEval.Ore.Lie.PSU.Small.Cell24

/-!
# Odd `n`: the unipotent radicals (Heisenberg groups) `radUO`, `radVO`

`radUO σ m` = elements of `Un` whose `rrO`-matrix is `[[ [[1,u],[0,1]], X ],[0, 1]]`
(upper unipotent in the `(m, 1, m)`-block structure); `radVO` the lower analogue.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] (σ : K →+* K) (m : ℕ)

/-- the upper unipotent radical, `n = m + 1 + m` -/
@[expose] def radUO : Subgroup (GL (Fin (m + 1 + m)) K) where
  carrier := {g | g ∈ Un σ (m + 1 + m) ∧ ∃ (u : Matrix (Fin m) (Fin 1) K)
    (X : Matrix (Fin m ⊕ Fin 1) (Fin m) K),
    rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
      fromBlocks (fromBlocks 1 u 0 1) X 0 1}
  one_mem' := ⟨(Un σ _).one_mem, 0, 0, by simp [fromBlocks_one]⟩
  mul_mem' := by
    rintro g h ⟨hg, u, X, hgX⟩ ⟨hh, u', X', hhX⟩
    refine ⟨(Un σ _).mul_mem hg hh, u + u', fromBlocks 1 u 0 1 * X' + X, ?_⟩
    rw [Units.val_mul, map_mul, hgX, hhX]
    simp [fromBlocks_multiply, add_comm]
    rfl
  inv_mem' := by
    rintro g ⟨hg, u, X, hgX⟩
    refine ⟨(Un σ _).inv_mem hg, -u, -(fromBlocks 1 (-u) 0 1 * X), ?_⟩
    have h : rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) *
        rrO K m ((g⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have h' : (fromBlocks (fromBlocks 1 (-u) 0 1) (-(fromBlocks 1 (-u) 0 1 * X)) 0 1 :
        Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K) *
        rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = 1 := by
      rw [hgX]
      simp [fromBlocks_multiply, ← fromBlocks_one]
      exact add_neg_cancel _
    calc rrO K m ((g⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)
        = (fromBlocks (fromBlocks 1 (-u) 0 1) (-(fromBlocks 1 (-u) 0 1 * X)) 0 1 *
          rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) *
          rrO K m ((g⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) := by
          rw [h', Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

end CFSG.LeanEval.Ore.SUn.Cell
