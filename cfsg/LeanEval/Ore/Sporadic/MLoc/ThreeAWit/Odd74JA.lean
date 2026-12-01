module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data
public import LeanEval.Ore.Sporadic.MLoc.J3A.Main4
public import LeanEval.Ore.Sporadic.MLoc.YLink

/-!
# J-side certificate for `comm_74`, class 74 pair A
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.HardMathSupport.Dickson.I271.TabMThreeA

@[expose] def xw74A : List ℕ := [8, 0, 9, 6, 1, 7, 3, 1, 4, 1, 6, 6]
@[expose] def zw74A : List ℕ := [2, 6, 9, 1, 5, 3, 4, 8, 10, 2, 0, 9]
@[expose] def gw74A : List ℕ := xw74A ++ zw74A ++ xw74A.reverse ++ zw74A.reverse
@[expose] def cw74A : List ℕ := [ 24, 21, 13, 21, 16, 12, 20, 25, 13, 15, 12, 15, 15, 15, 15, 15, 13, 15, 13, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 9, 11, 9, 11, 9, 11, 11, 9, 9, 11, 11, 9, 11, 7, 7, 5, 5, 7, 5, 7, 7, 5, 7, 7, 5, 5, 7, 5, 7, 7, 7, 0, 5, 13, 1, 17, 9 ]

theorem gw74A_even : gw74A.length % 2 = 0 := by decide
theorem gw74A_lt : ∀ c ∈ gw74A, c < 11 := by decide

-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 1600000 in
theorem conj_74A : IsConj (Fi24D.rep 74) (yJ (yWordC gw74A gw74A_even gw74A_lt)) := by
  obtain ⟨c, hc⟩ := CFSG.LeanEval.Ore.J3A.conj_of_wordEq 74 cw74A gw74A gw74A_even gw74A_lt
    (Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact isConj_iff.2 ⟨c, hc⟩

end CFSG.LeanEval.Ore.M
