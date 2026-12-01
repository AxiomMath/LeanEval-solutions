module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data
public import LeanEval.Ore.Sporadic.MLoc.J3A.Main4
public import LeanEval.Ore.Sporadic.MLoc.YLink

/-!
# J-side certificate for `comm_93`, pair A
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.HardMathSupport.Dickson.I271.TabMThreeA

@[expose] def xw93A : List ℕ := [2, 7, 9, 2, 3, 9, 3, 7, 9, 7, 6, 5, 3, 0, 9, 5, 0, 8, 5, 2]
@[expose] def zw93A : List ℕ := [1, 0, 3, 4, 10, 5, 2, 0, 7, 6, 0, 9, 2, 4, 10, 5, 9, 4, 2, 9]
@[expose] def gw93A : List ℕ := xw93A ++ zw93A ++ xw93A.reverse ++ zw93A.reverse
@[expose] def cw93A : List ℕ := [2, 18, 24, 8, 24, 2, 4, 6, 6, 4, 4, 6, 6, 4, 6, 4, 6, 4, 4, 6, 6, 4, 10, 8, 8, 17, 9, 14, 12, 12, 14, 14, 12, 12, 12, 12, 14, 14, 14, 12, 14, 12, 20, 12, 12, 19, 13, 20, 25]

theorem gw93A_even : gw93A.length % 2 = 0 := by decide
theorem gw93A_lt : ∀ c ∈ gw93A, c < 11 := by decide

-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 1600000 in
theorem conj_93A : IsConj (Fi24D.rep 93) (yJ (yWordC gw93A gw93A_even gw93A_lt)) := by
  obtain ⟨c, hc⟩ := CFSG.LeanEval.Ore.J3A.conj_of_wordEq 93 cw93A gw93A gw93A_even gw93A_lt
    (Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact isConj_iff.2 ⟨c, hc⟩

end CFSG.LeanEval.Ore.M
