module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data
public import LeanEval.Ore.Sporadic.MLoc.J3A.Main4
public import LeanEval.Ore.Sporadic.MLoc.YLink

/-!
# J-side certificate for `comm_88`, pair C
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.HardMathSupport.Dickson.I271.TabMThreeA

@[expose] def xw88C : List ℕ := [5, 4, 2, 4, 9, 3, 4, 2, 8, 2, 4, 0, 7, 6]
@[expose] def zw88C : List ℕ := [8, 8, 4, 8, 6, 9, 10, 5, 0, 5, 6, 9, 1, 10]
@[expose] def gw88C : List ℕ := xw88C ++ zw88C ++ xw88C.reverse ++ zw88C.reverse
@[expose] def cw88C : List ℕ := [12, 25, 16, 13, 16, 21, 13, 13, 13, 15, 15, 13, 13, 13, 13, 15, 13, 15, 15, 13, 15, 15, 13, 15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 9, 9, 9, 9, 11, 11, 11, 9, 11, 9, 11, 11, 4, 7, 7, 5, 7, 5, 5, 7, 7, 5, 5, 7, 5, 5, 7, 5, 7, 7, 7, 5, 0, 15, 7, 9, 3, 13]

theorem gw88C_even : gw88C.length % 2 = 0 := by decide
theorem gw88C_lt : ∀ c ∈ gw88C, c < 11 := by decide

-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 1600000 in
theorem conj_88C : IsConj (Fi24D.rep 88) (yJ (yWordC gw88C gw88C_even gw88C_lt)) := by
  obtain ⟨c, hc⟩ := CFSG.LeanEval.Ore.J3A.conj_of_wordEq 88 cw88C gw88C gw88C_even gw88C_lt
    (Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact isConj_iff.2 ⟨c, hc⟩

end CFSG.LeanEval.Ore.M
