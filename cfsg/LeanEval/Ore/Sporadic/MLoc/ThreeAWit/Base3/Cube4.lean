module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_4.Pairs
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Base3.Common

/-!
# Base lift of class 4: the chain word has order dividing 3 (base-point check, own file)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.KC.Fi24FixP CFSG.KC.Fi24NetPt
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three CFSG.LeanEval.Ore.Fi24D
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.YGroups.Y443 CFSG.LeanEval.Ore.MWord
  CFSG.Monster.Generated CFSG.Monster.Griess

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000 in
theorem lt_b3_4 : ∀ l ∈ J3A.ychain CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_4.yw, l < 26 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000 in
theorem cube_b3_4 :
    wordElt (J3A.ychain CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_4.yw ++ J3A.ychain CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_4.yw ++ J3A.ychain CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_4.yw) = wordElt [] :=
  Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel)

end CFSG.LeanEval.Ore.M
