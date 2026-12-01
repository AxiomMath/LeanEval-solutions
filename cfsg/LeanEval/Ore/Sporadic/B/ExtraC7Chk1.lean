module

public import LeanEval.Ore.Sporadic.B.ExtraC7Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C7

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hpre_3 : (XData.WtT gT qT iT iiT x y (pre 3).1 (pre 3).2).1 = 2 ^ 3 := by
  decide +kernel

theorem hpre_4 : (XData.WtT gT qT iT iiT x y (pre 4).1 (pre 4).2).1 = 2 ^ 4 := by
  decide +kernel

theorem hpre_5 : (XData.WtT gT qT iT iiT x y (pre 5).1 (pre 5).2).1 = 2 ^ 5 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C7
