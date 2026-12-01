module

public import LeanEval.Ore.Sporadic.B.ExtraC7Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C7

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hpre_15 : (XData.WtT gT qT iT iiT x y (pre 15).1 (pre 15).2).1 = 2 ^ 15 := by
  decide +kernel

theorem hpre_16 : (XData.WtT gT qT iT iiT x y (pre 16).1 (pre 16).2).1 = 2 ^ 16 := by
  decide +kernel

theorem hpre_17 : (XData.WtT gT qT iT iiT x y (pre 17).1 (pre 17).2).1 = 2 ^ 17 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C7
