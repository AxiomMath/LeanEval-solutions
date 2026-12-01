module

public import LeanEval.Ore.Lie.PSU.Small2.Cell.Conj
public import LeanEval.Ore.Lie.PSU.Small2.Cell.PertU
public import LeanEval.Ore.Lie.PSU.Small2.Cell.Field
public import LeanEval.Ore.Lie.PSU.Small.Cell5

/-!
# Elements of `radU`/`radV` from skew blocks, and field constants (piece C1)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2

open Matrix CFSG.LeanEval.Ore.SUn.Cell

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem exists_radU (U : Matrix (Fin m) (Fin m) K) (h : Jm K m * U + adjM σ U * Jm K m = 0) :
    ∃ u ∈ radU σ m, rr K m (u : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 U 0 1 := by
  refine ⟨glOfBlk m (fromBlocks 1 U 0 1) (fromBlocks 1 (-U) 0 1) (by simp [fromBlocks_multiply])
    (by simp [fromBlocks_multiply]), ⟨U, h, rr_glOfBlk _ _ _ _⟩, rr_glOfBlk _ _ _ _⟩

theorem exists_radV (V : Matrix (Fin m) (Fin m) K) (h : Jm K m * V + adjM σ V * Jm K m = 0) :
    ∃ w ∈ radV σ m, rr K m (w : Matrix (Fin (m + m)) (Fin (m + m)) K) = fromBlocks 1 0 V 1 := by
  refine ⟨glOfBlk m (fromBlocks 1 0 V 1) (fromBlocks 1 0 (-V) 1) (by simp [fromBlocks_multiply])
    (by simp [fromBlocks_multiply]), ⟨V, h, rr_glOfBlk _ _ _ _⟩, rr_glOfBlk _ _ _ _⟩

/-- constants in the field: a nonzero skew element and two distinct nonzero fixed elements -/
theorem field_consts [Finite K] {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) :
    ∃ c0 t1 t2 : K, c0 ≠ 0 ∧ σ c0 = -c0 ∧ t1 ≠ 0 ∧ t2 ≠ 0 ∧ t1 ≠ t2 ∧ σ t1 = t1 ∧ σ t2 = t2 := by
  obtain ⟨c0, hc0, hc0s⟩ := exists_skew_const hσ (exists_not_fixed hσq hK (by omega))
  obtain ⟨x, hx, hx0⟩ := exists_norm_ne_one hσq hK hq
  have hσx : σ x ≠ 0 := by rw [map_ne_zero]; exact hx0
  exact ⟨c0, 1, x * σ x, hc0, hc0s, one_ne_zero, mul_ne_zero hx0 hσx, fun h => hx h.symm,
    map_one σ, by rw [map_mul, hσ, mul_comm]⟩

end CFSG.LeanEval.Ore.SUn.Small2
