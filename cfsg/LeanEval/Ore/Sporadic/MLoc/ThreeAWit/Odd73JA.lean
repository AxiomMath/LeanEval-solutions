module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data
public import LeanEval.Ore.Sporadic.MLoc.J3A.Main4
public import LeanEval.Ore.Sporadic.MLoc.YLink

/-!
# J-side certificate for `comm_73`, pair D (`⁅x,z⁆^23 = ζ`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.HardMathSupport.Dickson.I271.TabMThreeA

@[expose] def xw73A : List ℕ := [7, 1, 8, 8, 3, 9, 5, 0, 5, 6, 8, 8]
@[expose] def zw73A : List ℕ := [4, 9, 1, 0, 3, 2, 10, 6, 3, 3, 1, 8]
@[expose] def gw73A : List ℕ := xw73A ++ zw73A ++ xw73A.reverse ++ zw73A.reverse
@[expose] def cw73A : List ℕ := [ 20, 14, 22, 16, 0, 2, 6, 6, 4, 4, 6, 4, 6, 6, 6, 6, 6, 4, 4, 6,    4, 4, 6, 4, 6, 4, 10, 10, 10, 8, 8, 8, 10, 10, 10, 8, 8, 8, 8, 10, 8, 8, 8,    8, 14, 14, 12, 12, 12, 14, 12, 14, 14, 12, 12, 14, 12, 12, 14, 12, 20, 18,    13 ]

theorem gw73A_even : gw73A.length % 2 = 0 := by decide
theorem gw73A_lt : ∀ c ∈ gw73A, c < 11 := by decide

-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 1600000 in
theorem conj_73A : IsConj (Fi24D.rep 73) (yJ (yWordC gw73A gw73A_even gw73A_lt)) := by
  obtain ⟨c, hc⟩ := CFSG.LeanEval.Ore.J3A.conj_of_wordEq 73 cw73A gw73A gw73A_even gw73A_lt
    (Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact isConj_iff.2 ⟨c, hc⟩

end CFSG.LeanEval.Ore.M
