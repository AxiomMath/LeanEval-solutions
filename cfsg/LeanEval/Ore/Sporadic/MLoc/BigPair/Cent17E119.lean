module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.W119.Main
public import LeanEval.Ore.Sporadic.MLoc.BigPair.WordsLemma

/-!
# BigPair: an element of order `119` in `Gmat`

`W119.w119_eq` (kernel-checked) gives a word `wy` of length `6` with `gw (wy^119) = 1`,
`gw (wy^17) ≠ 1`, `gw (wy^7) ≠ 1`; hence `orderOf (gw wy) = 119 = 7 * 17`.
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
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W119

/-- The Monster `Gmat` has an element of order `119` (class `119A`), certified by a kernel-checked
word of length `6`. -/
theorem exists_orderOf_119 : ∃ e : Gmat, orderOf e = 119 := by
  obtain ⟨h0, h1, h2⟩ := w119_eq
  have a0 : gw (List.replicate 119 wy).flatten = gw [] := eq_gw h0 rfl rfl
  have a1 : gw (List.replicate 17 wy).flatten ≠ gw [] := ne_gw h1 rfl rfl
  have a2 : gw (List.replicate 7 wy).flatten ≠ gw [] := ne_gw h2 rfl rfl
  rw [gw_rep, gw_nil] at a0 a1 a2
  refine ⟨gw wy, ?_⟩
  have hd : orderOf (gw wy) ∣ 7 * 17 := orderOf_dvd_of_pow_eq_one a0
  have h7 : ¬ orderOf (gw wy) ∣ 7 := fun h => a2 (orderOf_dvd_iff_pow_eq_one.1 h)
  have h17 : ¬ orderOf (gw wy) ∣ 17 := fun h => a1 (orderOf_dvd_iff_pow_eq_one.1 h)
  have : orderOf (gw wy) = 1 ∨ orderOf (gw wy) = 7 ∨ orderOf (gw wy) = 17 ∨
      orderOf (gw wy) = 119 := by
    have hm : orderOf (gw wy) ∈ Nat.divisors 119 := by simpa using hd
    have : Nat.divisors 119 = {1, 7, 17, 119} := by decide
    rw [this] at hm; simpa using hm
  rcases this with h | h | h | h
  · exact absurd (by rw [h]; exact one_dvd _) h7
  · exact absurd (by rw [h]) h7
  · exact absurd (by rw [h]) h17
  · exact h

end CFSG.LeanEval.Ore.M.BigPair
