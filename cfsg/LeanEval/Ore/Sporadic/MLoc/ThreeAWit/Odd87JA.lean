module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data
public import LeanEval.Ore.Sporadic.MLoc.J3A.Main4
public import LeanEval.Ore.Sporadic.MLoc.YLink

/-!
# J-side certificate for `comm_87`, pair A
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.HardMathSupport.Dickson.I271.TabMThreeA

@[expose] def xw87A : List ℕ := [0, 5, 0, 8, 5, 9, 7, 1, 10, 0, 2, 1, 5, 3, 0, 8]
@[expose] def zw87A : List ℕ := [5, 6, 9, 9, 10, 1, 4, 1, 5, 2, 1, 7, 0, 0, 5, 5]
@[expose] def gw87A : List ℕ := xw87A ++ zw87A ++ xw87A.reverse ++ zw87A.reverse
@[expose] def cw87A : List ℕ := [12, 22, 10, 22, 4, 2, 6, 4, 4, 6, 6, 4, 6, 6, 4, 6, 4, 6, 4, 6, 6, 6, 4, 6, 10, 10, 10, 8, 10, 8, 10, 8, 8, 8, 10, 10, 10, 8, 8, 8, 8, 14, 12, 12, 14, 14, 14, 12, 12, 14, 12, 14, 12, 12, 14, 13, 24, 12, 12, 17, 13, 20, 25]

theorem gw87A_even : gw87A.length % 2 = 0 := by decide
theorem gw87A_lt : ∀ c ∈ gw87A, c < 11 := by decide

-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 1600000 in
theorem conj_87A : IsConj (Fi24D.rep 87) (yJ (yWordC gw87A gw87A_even gw87A_lt)) := by
  obtain ⟨c, hc⟩ := CFSG.LeanEval.Ore.J3A.conj_of_wordEq 87 cw87A gw87A gw87A_even gw87A_lt
    (Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact isConj_iff.2 ⟨c, hc⟩

end CFSG.LeanEval.Ore.M
