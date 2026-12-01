module
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicTailModuli

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.NaturalModulusFloor

/-- Exact natural index range for a positive complementary modulus under a real conductor cutoff. -/
lemma mem_moduli {q r : ℕ}[NeZero q]{Q L : ℝ}(hQ : 0≤Q) :
    r∈DyadicTailModuli.moduli q Q L ↔ r+1≤⌊Q^L/(q:ℝ)⌋₊ := by
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [DyadicTailModuli.mem_moduli (NeZero.one_le : 1≤q) hQ]
  rw [Nat.le_floor_iff (div_nonneg (Real.rpow_nonneg hQ L) hq.le),le_div_iff₀ hq]
  simp only [Nat.cast_mul]
  rw [mul_comm]

end DirichletWeylBound.NaturalModulusFloor
