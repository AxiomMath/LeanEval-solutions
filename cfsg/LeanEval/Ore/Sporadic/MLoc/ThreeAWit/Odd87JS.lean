module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data
public import LeanEval.Ore.Sporadic.MLoc.J3A.Main4
public import LeanEval.Ore.Sporadic.MLoc.YLink

/-!
# J-side certificate for `comm_87`, pair S (A swapped)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.HardMathSupport.Dickson.I271.TabMThreeA

@[expose] def xw87S : List ℕ := [5, 6, 9, 9, 10, 1, 4, 1, 5, 2, 1, 7, 0, 0, 5, 5]
@[expose] def zw87S : List ℕ := [0, 5, 0, 8, 5, 9, 7, 1, 10, 0, 2, 1, 5, 3, 0, 8]
@[expose] def gw87S : List ℕ := xw87S ++ zw87S ++ xw87S.reverse ++ zw87S.reverse
@[expose] def cw87S : List ℕ := [ 13, 16, 12, 12, 16, 13, 15, 13, 13, 13, 15, 15, 13, 15, 13, 15,   13, 13, 15, 15, 13, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 9, 11, 11, 9, 9, 11, 11,   9, 11, 11, 11, 9, 5, 7, 5, 5, 7, 5, 7, 7, 5, 5, 7, 7, 5, 5, 7, 5, 5, 7, 5,   3, 19, 11, 5, 11, 15 ]

theorem gw87S_even : gw87S.length % 2 = 0 := by decide
theorem gw87S_lt : ∀ c ∈ gw87S, c < 11 := by decide

-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 1600000 in
theorem conj_87S : IsConj (Fi24D.rep 87) (yJ (yWordC gw87S gw87S_even gw87S_lt)) := by
  obtain ⟨c, hc⟩ := CFSG.LeanEval.Ore.J3A.conj_of_wordEq 87 cw87S gw87S gw87S_even gw87S_lt
    (Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact isConj_iff.2 ⟨c, hc⟩

end CFSG.LeanEval.Ore.M
