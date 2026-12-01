module

public import LeanEval.Ore.Sporadic.B.ExtraC7Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C7

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hpre_12 : (XData.WtT gT qT iT iiT x y (pre 12).1 (pre 12).2).1 = 2 ^ 12 := by
  decide +kernel

theorem hpre_13 : (XData.WtT gT qT iT iiT x y (pre 13).1 (pre 13).2).1 = 2 ^ 13 := by
  decide +kernel

theorem hpre_14 : (XData.WtT gT qT iT iiT x y (pre 14).1 (pre 14).2).1 = 2 ^ 14 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C7
