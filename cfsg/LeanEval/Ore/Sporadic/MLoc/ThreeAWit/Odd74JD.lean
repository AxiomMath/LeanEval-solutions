module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data
public import LeanEval.Ore.Sporadic.MLoc.J3A.Main4
public import LeanEval.Ore.Sporadic.MLoc.YLink

/-!
# J-side certificate for `comm_74`, class 74 pair D swapped
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.HardMathSupport.Dickson.I271.TabMThreeA

@[expose] def xw74D : List ℕ := [7, 1, 8, 8, 3, 9, 5, 0, 5, 6, 8, 8]
@[expose] def zw74D : List ℕ := [4, 9, 1, 0, 3, 2, 10, 6, 3, 3, 1, 8]
@[expose] def gw74S : List ℕ := zw74D ++ xw74D ++ zw74D.reverse ++ xw74D.reverse
@[expose] def cw74S : List ℕ := [12, 14, 2, 14, 16, 1, 6, 6, 4, 6, 6, 4, 6, 4, 4, 6, 6, 6, 4, 6, 6, 6, 5, 8, 8, 8, 10, 10, 8, 10, 8, 8, 8, 10, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 14, 14, 12, 12, 12, 14, 14, 14, 12, 14, 12, 12, 12, 14, 13, 21, 18, 12, 24, 21]

theorem gw74S_even : gw74S.length % 2 = 0 := by decide
theorem gw74S_lt : ∀ c ∈ gw74S, c < 11 := by decide

-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 1600000 in
theorem conj_74S : IsConj (Fi24D.rep 74) (yJ (yWordC gw74S gw74S_even gw74S_lt)) := by
  obtain ⟨c, hc⟩ := CFSG.LeanEval.Ore.J3A.conj_of_wordEq 74 cw74S gw74S gw74S_even gw74S_lt
    (Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact isConj_iff.2 ⟨c, hc⟩

end CFSG.LeanEval.Ore.M
