module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data
public import LeanEval.Ore.Sporadic.MLoc.J3A.Main4
public import LeanEval.Ore.Sporadic.MLoc.YLink

/-!
# J-side certificate for `comm_57`, pair A
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.HardMathSupport.Dickson.I271.TabMThreeA

@[expose] def xw57PT0 : List ℕ := [2, 4, 1, 8, 6, 10, 0, 2]
@[expose] def zw57PT0 : List ℕ := [3, 0, 6, 5, 9, 7, 2, 1]
@[expose] def gw57PT0 : List ℕ := xw57PT0 ++ zw57PT0 ++ xw57PT0.reverse ++ zw57PT0.reverse
@[expose] def cw57PT0 : List ℕ := [ 10, 12, 8, 24, 12, 2, 6, 6, 4, 6, 4, 6, 6, 4, 6, 6, 6, 6, 4, 4,  6, 4, 4, 6, 4, 8, 10, 10, 8, 8, 10, 8, 10, 8, 10, 8, 10, 8, 10, 10, 8, 8,  14, 14, 14, 12, 12, 12, 14, 12, 12, 14, 14, 12, 12, 14, 14, 12, 22, 20, 13 ]

theorem gw57PT0_even : gw57PT0.length % 2 = 0 := by decide
theorem gw57PT0_lt : ∀ c ∈ gw57PT0, c < 11 := by decide

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1600000 in
theorem conj_57PT0 : IsConj (Fi24D.rep 57) (yJ (yWordC gw57PT0 gw57PT0_even gw57PT0_lt)) := by
  obtain ⟨c, hc⟩ := CFSG.LeanEval.Ore.J3A.conj_of_wordEq 57 cw57PT0 gw57PT0 gw57PT0_even gw57PT0_lt
    (Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact isConj_iff.2 ⟨c, hc⟩

end CFSG.LeanEval.Ore.M
