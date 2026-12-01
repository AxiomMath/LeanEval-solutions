module

public import LeanEval.Ore.Lie.PSU.Small.Cell16

/-!
# Radicals and Levi elements lie in `Un` / `SUn` (even `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem mem_Un_iff (g : GL (Fin (m + m)) K) :
    g ∈ Un σ (m + m) ↔ adjM σ (rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K)) *
      Jb K (Jm K m) * rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K) = Jb K (Jm K m) := by
  show adjN σ _ * Jn (m + m) * _ = Jn (m + m) ↔ _
  rw [← (rr K m).injective.eq_iff, map_mul, map_mul, rr_adj, rr_Jn]

theorem det_rr (g : GL (Fin (m + m)) K) :
    (rr K m (g : Matrix (Fin (m + m)) (Fin (m + m)) K)).det =
      (g : Matrix (Fin (m + m)) (Fin (m + m)) K).det :=
  Matrix.det_reindex_self _ _

theorem radU_le_SUn (hσ : ∀ x, σ (σ x) = x) : radU σ m ≤ SUn σ (m + m) := by
  rintro g ⟨X, hX, hg⟩
  refine ⟨(mem_Un_iff g).2 ?_, ?_⟩
  · rw [hg]
    simp only [Jb, adjM_fromBlocks, adjM_one, adjM_zero, fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, fromBlocks_inj]
    refine ⟨trivial, trivial, trivial, ?_⟩
    exact hX
  · rw [← det_rr, hg]; simp [det_fromBlocks_zero₂₁]

theorem radV_le_SUn (hσ : ∀ x, σ (σ x) = x) : radV σ m ≤ SUn σ (m + m) := by
  rintro g ⟨X, hX, hg⟩
  refine ⟨(mem_Un_iff g).2 ?_, ?_⟩
  · rw [hg]
    simp only [Jb, adjM_fromBlocks, adjM_one, adjM_zero, fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, fromBlocks_inj]
    exact ⟨(add_comm _ _).trans hX, trivial, trivial, trivial⟩
  · rw [← det_rr, hg]; simp [det_fromBlocks_zero₁₂]

end CFSG.LeanEval.Ore.SUn.Cell
