module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.WordsLemma
public import LeanEval.Ore.Sporadic.MLoc.BigPair.W51.Main

/-!
# BigPair: an element of order `51` in `Gmat`

`W51.w51_eq` (kernel-checked, `kd_run`) gives a word `w` (`107` letters) with `gw (w^51) = 1`,
`gw (w^17) ≠ 1`, `gw (w^3) ≠ 1`; hence `gw w` has order `51` (the proper divisors of `51` divide `3` or
`17`).  Such an element lies in `C(17A) = 17 × L₃(2)` (class `51A`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.AxisCount CFSG.Monster.Generated CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W51

theorem w51_e0 : (pp.getD 0 ([], [])) = (l0, r0) := rfl
theorem w51_e3 : (pp.getD 3 ([], [])) = (l1, r1) := rfl
theorem w51_e4 : (pp.getD 4 ([], [])) = (l2, r2) := rfl

/-- An element of order `51` in the Monster model `Gmat`. -/
theorem exists_orderOf_51 : ∃ e : Gmat, orderOf e = 51 := by
  obtain ⟨h0, h1, h2⟩ := w51_eq
  rw [w51_e0] at h0
  rw [w51_e3] at h1
  rw [w51_e4] at h2
  have a0 := eq_gw (a := (List.replicate 51 w).flatten) (b := []) h0 rfl rfl
  have a1 := ne_gw (a := (List.replicate 17 w).flatten) (b := []) h1 rfl rfl
  have a2 := ne_gw (a := (List.replicate 3 w).flatten) (b := []) h2 rfl rfl
  rw [gw_rep, gw_nil] at a0 a1 a2
  refine ⟨gw w, ?_⟩
  have hd : orderOf (gw w) ∣ 51 := orderOf_dvd_of_pow_eq_one a0
  have hm : orderOf (gw w) ∈ Nat.divisors 51 := by simp [hd]
  have hdiv : Nat.divisors 51 = {1, 3, 17, 51} := by decide
  rw [hdiv] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h
  · exfalso; apply a2
    have := pow_orderOf_eq_one (gw w)
    rw [h] at this; simp at this; simp [this]
  · exfalso; apply a2
    rw [← h]; exact pow_orderOf_eq_one _
  · exfalso; apply a1
    rw [← h]; exact pow_orderOf_eq_one _
  · exact h

end CFSG.LeanEval.Ore.M.BigPair
