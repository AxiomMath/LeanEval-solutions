module

public import LeanEval.Ore.Sporadic.B.ExtraC7Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C7

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hpre_6 : (XData.WtT gT qT iT iiT x y (pre 6).1 (pre 6).2).1 = 2 ^ 6 := by
  decide +kernel

theorem hpre_7 : (XData.WtT gT qT iT iiT x y (pre 7).1 (pre 7).2).1 = 2 ^ 7 := by
  decide +kernel

theorem hpre_8 : (XData.WtT gT qT iT iiT x y (pre 8).1 (pre 8).2).1 = 2 ^ 8 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C7
