module

public import LeanEval.Ore.Sporadic.B.ExtraC1Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C1

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hpre_20 : (XData.WtT gT qT iT iiT x y (pre 20).1 (pre 20).2).1 = 2 ^ 20 := by
  decide +kernel

theorem hpre_21 : (XData.WtT gT qT iT iiT x y (pre 21).1 (pre 21).2).1 = 2 ^ 21 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C1
