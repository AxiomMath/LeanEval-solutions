module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data
public import LeanEval.Ore.Sporadic.MLoc.J3A.Main4
public import LeanEval.Ore.Sporadic.MLoc.YLink

/-!
# J-side certificate for `comm_88`, pair C, swapped
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.HardMathSupport.Dickson.I271.TabMThreeA

@[expose] def xw88Ci : List ℕ := [8, 8, 4, 8, 6, 9, 10, 5, 0, 5, 6, 9, 1, 10]
@[expose] def zw88Ci : List ℕ := [5, 4, 2, 4, 9, 3, 4, 2, 8, 2, 4, 0, 7, 6]
@[expose] def gw88Ci : List ℕ := xw88Ci ++ zw88Ci ++ xw88Ci.reverse ++ zw88Ci.reverse
@[expose] def cw88Ci : List ℕ := [ 2, 8, 20, 3, 1, 6, 6, 6, 6, 6, 4, 4, 6, 4, 6, 8, 10, 8, 8, 8, 10, 10, 10, 8, 8, 8, 10, 8, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 12, 14, 12, 12, 14, 14, 12, 12, 12, 12, 14, 12, 14, 14, 12, 23, 18, 13, 20, 25 ]

theorem gw88Ci_even : gw88Ci.length % 2 = 0 := by decide
theorem gw88Ci_lt : ∀ c ∈ gw88Ci, c < 11 := by decide

-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 1600000 in
theorem conj_88Ci : IsConj (Fi24D.rep 88) (yJ (yWordC gw88Ci gw88Ci_even gw88Ci_lt)) := by
  obtain ⟨c, hc⟩ := CFSG.LeanEval.Ore.J3A.conj_of_wordEq 88 cw88Ci gw88Ci gw88Ci_even gw88Ci_lt
    (Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact isConj_iff.2 ⟨c, hc⟩

end CFSG.LeanEval.Ore.M
