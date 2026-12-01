module

public import LeanEval.Ore.Sporadic.B.ExtraC17Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C17

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hpre_4 : (XData.WtT gT qT iT iiT x y (pre 4).1 (pre 4).2).1 = 2 ^ 4 := by
  decide +kernel

theorem hpre_5 : (XData.WtT gT qT iT iiT x y (pre 5).1 (pre 5).2).1 = 2 ^ 5 := by
  decide +kernel

theorem hpre_6 : (XData.WtT gT qT iT iiT x y (pre 6).1 (pre 6).2).1 = 2 ^ 6 := by
  decide +kernel

theorem hpre_7 : (XData.WtT gT qT iT iiT x y (pre 7).1 (pre 7).2).1 = 2 ^ 7 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C17
