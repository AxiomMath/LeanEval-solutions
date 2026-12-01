module

public import LeanEval.Ore.Sporadic.MLoc.Cg13.Final
public import LeanEval.Ore.Sporadic.MLoc.Cg13.I13Id0

/-!
# `CgLp 13 {13, 26, 104}`

Modulo the `B`-level bound `|C_B(s)| ≤ 312` for elements `s` of order 13, and the split pieces
`CgL3root`, `CgL3B`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Blueprint CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.LeanEval.Ore.M.Cg13.I13 CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

/-- **`CgLp 13 {13, 26, 104}`**, modulo the `B`-level centraliser bound `|C_B(s)| ≤ 312` for `s` of order 13
and the pieces `CgL3root`, `CgL3B`. -/
theorem cgLp13 [Finite NativeSporadic.B] (h0 : CgL0) (h3r : CgL3root) (h3B : CgL3B)
    (hB : ∀ s : NativeSporadic.B, orderOf s = 13 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 312) :
    CgLp 13 {13, 26, 104} :=
  cgLp13_of_data h0 h3r h3B hB (Y := gw w13_Y) (A := gw w13_A) (B := gw w13_B) (E := gw w13_E)
    hY hY1 hA4 hB2 hBA hYA hYB hYE hE hE1 (by rw [← gw_tStarW]; exact hET)

/-- `CgLp 13` from `Cg13Three` instead of `CgL3root`, `CgL3B` (no circularity with `CgL3B`). -/
theorem cgLp13' [Finite NativeSporadic.B] (h0 : CgL0) (h3 : Cg13Three)
    (hB : ∀ s : NativeSporadic.B, orderOf s = 13 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 312) :
    CgLp 13 {13, 26, 104} :=
  cgLp13_of_data' h0 h3 hB (Y := gw w13_Y) (A := gw w13_A) (B := gw w13_B) (E := gw w13_E)
    hY hY1 hA4 hB2 hBA hYA hYB hYE hE hE1 (by rw [← gw_tStarW]; exact hET)

end CFSG.LeanEval.Ore.M
