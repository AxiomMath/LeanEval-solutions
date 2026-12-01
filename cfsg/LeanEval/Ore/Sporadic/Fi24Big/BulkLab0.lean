module

public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_0
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_1
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_2
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_3
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_4
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_5
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_6
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_7
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_8
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_9
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_10
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_11
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_12
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_13
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_14
public import LeanEval.Ore.Sporadic.Fi24Big.Lab0Chk_15

/-!
# Fi24' bulk evaluation: `lab0O1` agrees with the tables (glue of `Lab0Chk_i`)
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

theorem all_range {p : ℕ → Bool} {lo len : ℕ} (h : (List.range' lo len).all p = true) :
    ∀ u, lo ≤ u → u < lo + len → p u = true := by
  intro u h1 h2
  rw [List.all_eq_true] at h
  exact h u (List.mem_range'.2 ⟨u - lo, by omega, by omega⟩)

theorem lab0O1_spec : ∀ u < 306936, lab0O1.testBit u = inO1B (piF u) := by
  intro u hu
  have : (u < 20000) ∨ (20000 ≤ u ∧ u < 40000) ∨ (40000 ≤ u ∧ u < 60000) ∨ (60000 ≤ u ∧ u < 80000) ∨ (80000 ≤ u ∧ u < 100000) ∨ (100000 ≤ u ∧ u < 120000) ∨ (120000 ≤ u ∧ u < 140000) ∨ (140000 ≤ u ∧ u < 160000) ∨ (160000 ≤ u ∧ u < 180000) ∨ (180000 ≤ u ∧ u < 200000) ∨ (200000 ≤ u ∧ u < 220000) ∨ (220000 ≤ u ∧ u < 240000) ∨ (240000 ≤ u ∧ u < 260000) ∨ (260000 ≤ u ∧ u < 280000) ∨ (280000 ≤ u ∧ u < 300000) ∨ (300000 ≤ u ∧ u < 306936) := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact beq_iff_eq.1 (all_range lab0_chk_0 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_1 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_2 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_3 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_4 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_5 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_6 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_7 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_8 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_9 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_10 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_11 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_12 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_13 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_14 u (by omega) (by omega))
  · exact beq_iff_eq.1 (all_range lab0_chk_15 u (by omega) (by omega))

end CFSG.LeanEval.Ore.Fi24S
