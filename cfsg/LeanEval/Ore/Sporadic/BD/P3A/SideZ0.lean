module

public import LeanEval.Ore.Sporadic.BD.P3A.SideDefs
public import LeanEval.Ore.Sporadic.BD.P3A.S0Facts
public import LeanEval.Ore.Sporadic.BD.P3A.Z0Facts

/-!
# P3A: the last tree element, to the 8th power, is conjugate to `regS 1125` 
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Monster.B.Fischer
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
  CFSG.LeanEval.Ore.P3A CFSG.LeanEval.Ore.Fi22S CFSG.Blueprint CFSG.Monster.Existence
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

/-- `treeQ C D (spec 18) ^ 8` is conjugate to `regS 1125` (the matrix `ZB`). -/
theorem side_z0 : Z0Facts (regS 110) (regS 161) (regS 1125) := by
  exact z0Facts_proved

end CFSG.HardMathSupport.Dickson.I271
