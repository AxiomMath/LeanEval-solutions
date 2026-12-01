module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data
public import LeanEval.Ore.Sporadic.MLoc.J3A.Main4
public import LeanEval.Ore.Sporadic.MLoc.YLink

/-!
# J-side certificate for `comm_73`, pair A swapped (`⁅z,x⁆ = ⁅x,z⁆⁻¹`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.HardMathSupport.Dickson.I271.TabMThreeA

@[expose] def xw73B : List ℕ := [2, 6, 9, 1, 5, 3, 4, 8, 10, 2, 0, 9]
@[expose] def zw73B : List ℕ := [8, 0, 9, 6, 1, 7, 3, 1, 4, 1, 6, 6]
@[expose] def gw73B : List ℕ := xw73B ++ zw73B ++ xw73B.reverse ++ zw73B.reverse
@[expose] def cw73B : List ℕ := [ 24, 21, 12, 17, 13, 13, 22, 13, 15, 13, 15, 13, 13, 15, 15, 13,    13, 15, 13, 13, 13, 13, 9, 9, 11, 9, 11, 11, 11, 11, 9, 11, 9, 11, 11, 9,    9, 5, 7, 7, 7, 5, 5, 7, 5, 5, 7, 5, 5, 7, 5, 7, 5, 5, 7, 0, 11, 15, 1, 17,    3 ]

theorem gw73B_even : gw73B.length % 2 = 0 := by decide
theorem gw73B_lt : ∀ c ∈ gw73B, c < 11 := by decide

-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 1600000 in
theorem conj_73B : IsConj (Fi24D.rep 73) (yJ (yWordC gw73B gw73B_even gw73B_lt)) := by
  obtain ⟨c, hc⟩ := CFSG.LeanEval.Ore.J3A.conj_of_wordEq 73 cw73B gw73B gw73B_even gw73B_lt
    (Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact isConj_iff.2 ⟨c, hc⟩

end CFSG.LeanEval.Ore.M
