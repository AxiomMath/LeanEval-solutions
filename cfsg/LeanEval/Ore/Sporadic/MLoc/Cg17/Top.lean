module

public import LeanEval.Ore.Sporadic.MLoc.Cg17.Final
public import LeanEval.Ore.Sporadic.MLoc.Cg17.I17Id0

/-!
# `CgLp 17 {17, 34}`

Modulo the `B`-level bound `|C_B(s)| ≤ 68` for elements `s` of order 17.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Blueprint CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.LeanEval.Ore.M.Cg17.I17

/-- **`CgLp 17 {17, 34}`**, modulo the `B`-level centraliser bound `|C_B(s)| ≤ 68` for `s` of order 17. -/
theorem cgLp17 [Finite NativeSporadic.B] (h0 : CgL0)
    (hB : ∀ s : NativeSporadic.B, orderOf s = 17 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 68) :
    CgLp 17 {17, 34} :=
  cgLp17_of_data h0 hB (Y := gw w17_Y) (R := gw w17_R) (S := gw w17_S) hY hY1 hR2 hS2 hYR hYS
    (by rw [hR3]; exact hSR)

end CFSG.LeanEval.Ore.M
