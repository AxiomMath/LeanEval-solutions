module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data
public import LeanEval.Ore.Sporadic.MLoc.J3A.Main4
public import LeanEval.Ore.Sporadic.MLoc.YLink

/-!
# J-side certificate for `comm_93`, swapped pair A (⁅z,x⁆)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.HardMathSupport.Dickson.I271.TabMThreeA

@[expose] def xw93S : List ℕ := [1, 0, 3, 4, 10, 5, 2, 0, 7, 6, 0, 9, 2, 4, 10, 5, 9, 4, 2, 9]
@[expose] def zw93S : List ℕ := [2, 7, 9, 2, 3, 9, 3, 7, 9, 7, 6, 5, 3, 0, 9, 5, 0, 8, 5, 2]
@[expose] def gw93S : List ℕ := xw93S ++ zw93S ++ xw93S.reverse ++ zw93S.reverse
@[expose] def cw93S : List ℕ := [2, 18, 24, 8, 24, 2, 6, 4, 6, 6, 4, 6, 6, 6, 6, 6, 6, 4, 6, 6, 6, 4, 6, 6, 8, 10, 10, 8, 10, 10, 8, 10, 8, 10, 8, 8, 10, 8, 8, 12, 12, 14, 12, 14, 12, 12, 14, 12, 12, 14, 12, 12, 14, 24, 17]

theorem gw93S_even : gw93S.length % 2 = 0 := by decide
theorem gw93S_lt : ∀ c ∈ gw93S, c < 11 := by decide

-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 1600000 in
theorem conj_93S : IsConj (Fi24D.rep 93) (yJ (yWordC gw93S gw93S_even gw93S_lt)) := by
  obtain ⟨c, hc⟩ := CFSG.LeanEval.Ore.J3A.conj_of_wordEq 93 cw93S gw93S gw93S_even gw93S_lt
    (Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact isConj_iff.2 ⟨c, hc⟩

end CFSG.LeanEval.Ore.M
