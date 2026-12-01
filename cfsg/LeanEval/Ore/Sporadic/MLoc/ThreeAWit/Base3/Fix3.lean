module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_3.Pairs
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Base3.Common

/-!
# Base lift of class 3: fixed-point count of the chain word (heavy kernel check, own file)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.KC.Fi24FixP CFSG.KC.Fi24NetPt
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three CFSG.LeanEval.Ore.Fi24D
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.YGroups.Y443 CFSG.LeanEval.Ore.MWord
  CFSG.Monster.Generated CFSG.Monster.Griess

/-- the chain word of `yw` fixes exactly `fixT 3` points -/
theorem fix_b3_3 : fixOK (planeL CFSG.KD.Fi24Net.NW) (J3A.ychain CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_3.yw) 3240 = true := by quickRfl

end CFSG.LeanEval.Ore.M
