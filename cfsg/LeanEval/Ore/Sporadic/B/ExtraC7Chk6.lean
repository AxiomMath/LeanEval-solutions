module

public import LeanEval.Ore.Sporadic.B.ExtraC7Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C7

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hpre_18 : (XData.WtT gT qT iT iiT x y (pre 18).1 (pre 18).2).1 = 2 ^ 18 := by
  decide +kernel

theorem hpre_19 : (XData.WtT gT qT iT iiT x y (pre 19).1 (pre 19).2).1 = 2 ^ 19 := by
  decide +kernel

theorem hpre_20 : (XData.WtT gT qT iT iiT x y (pre 20).1 (pre 20).2).1 = 2 ^ 20 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C7
