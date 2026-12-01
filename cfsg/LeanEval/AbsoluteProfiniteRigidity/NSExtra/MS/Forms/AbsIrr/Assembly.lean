module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.CaseAOrbits
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.CaseB

/-!
# Absolutely irreducible subgroups: real-number bookkeeping for the class counts (node 13)

`BLUEPRINT-AbsIrr.md` §4, node 13.  Only the real-number bookkeeping `classes_le_qpoly` remains in
this file: from a hypothesis `hS1` bounding the number of `GL`-classes of quasisimple absolutely
irreducible subgroups of `SL_n(K)` for `n ≥ 3` by `C · qpoly c n q` (the shape of the random generation development's S1),
together with the Dickson-based bound
`quasisimple_two_dim` for `n = 2`, it derives a uniform `qpoly` bound for all `m ≥ 2`.

`caseB_orbits` was removed (superseded by `Abs3ViaPSL`) to keep an unfinished assembly out of the closure.  `caseA_orbits` now lives in `AbsIrr/CaseAOrbits.lean`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix RandomGeneration RandomGeneration.ClassS RandomGeneration.AschLinS

/-- Real-number bookkeeping: the class counts `B m` of `QS F m` are bounded by
`C₁ · qpoly c₁ m q` for all `m ≥ 2` (S1 for `m ≥ 3`, node 11 for `m = 2`).
The constants become `max C 3` and `max c 1`. -/
theorem classes_le_qpoly {C c : ℝ} (hC : 0 ≤ C)
    (hS1 : ∀ (K : Type) [Field K] [Fintype K] (n : ℕ), 3 ≤ n →
      ((glClass '' QS K n).ncard : ℝ) ≤ C * qpoly c n (Fintype.card K))
    (F : Type) [Field F] [Fintype F] (m : ℕ) (hm : 2 ≤ m) :
    ((glClass '' QS F m).ncard : ℝ) ≤ max C 3 * qpoly (max c 1) m (Fintype.card F) := by
  have hq : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hC1 : C ≤ max C 3 := le_max_left _ _
  have hq0 : 0 ≤ qpoly (max c 1) m (Fintype.card F) := qpoly_nonneg hq
  rcases Nat.lt_or_ge m 3 with h3 | h3
  · have hm2 : m = 2 := by omega
    subst hm2
    have h2 := quasisimple_two_dim F
    have hL : 0 ≤ Real.logb 2 (Fintype.card F) := Real.logb_nonneg one_lt_two hq
    have hge : Real.logb 2 (Fintype.card F) + 1 ≤ qpoly (max c 1) ((2 : ℕ) : ℝ) (Fintype.card F) := by
      unfold qpoly
      have e1 : 1 ≤ Real.exp (max c 1 * Real.sqrt (((2 : ℕ) : ℝ) + 1)) :=
        Real.one_le_exp (by positivity)
      have hc1 : (1 : ℝ) ≤ max c 1 := le_max_right _ _
      have hl3 : 0 ≤ Real.logb 2 (((2 : ℕ) : ℝ) + 1) :=
        Real.logb_nonneg one_lt_two (by norm_num)
      have e2 : Real.logb 2 (Fintype.card F) + 1 ≤
          (Real.logb 2 (Fintype.card F) + 1) ^
            (max c 1 * Real.logb 2 (((2 : ℕ) : ℝ) + 1) + max c 1) := by
        calc Real.logb 2 (Fintype.card F) + 1
            = (Real.logb 2 (Fintype.card F) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      calc Real.logb 2 (Fintype.card F) + 1
          = 1 * (Real.logb 2 (Fintype.card F) + 1) := (one_mul _).symm
        _ ≤ _ := mul_le_mul e1 e2 (by linarith) (by positivity)
    have hC3 : (3 : ℝ) ≤ max C 3 := le_max_right _ _
    calc ((glClass '' QS F 2).ncard : ℝ) ≤ Real.logb 2 (Fintype.card F) + 3 := h2
      _ ≤ 3 * qpoly (max c 1) ((2 : ℕ) : ℝ) (Fintype.card F) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hC3 hq0
  · calc ((glClass '' QS F m).ncard : ℝ) ≤ C * qpoly c m (Fintype.card F) := hS1 F m h3
      _ ≤ C * qpoly (max c 1) m (Fintype.card F) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact qpoly_mono_c' (le_max_left _ _) (Nat.cast_nonneg _) hq
      _ ≤ _ := mul_le_mul_of_nonneg_right hC1 hq0

end NikolovSegal.MS.Forms.AbsIrr
