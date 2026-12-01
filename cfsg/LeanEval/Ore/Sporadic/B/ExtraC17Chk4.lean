module

public import LeanEval.Ore.Sporadic.B.ExtraC17Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C17

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hpre_16 : (XData.WtT gT qT iT iiT x y (pre 16).1 (pre 16).2).1 = 2 ^ 16 := by
  decide +kernel

theorem hpre_17 : (XData.WtT gT qT iT iiT x y (pre 17).1 (pre 17).2).1 = 2 ^ 17 := by
  decide +kernel

theorem hpre_18 : (XData.WtT gT qT iT iiT x y (pre 18).1 (pre 18).2).1 = 2 ^ 18 := by
  decide +kernel

theorem hpre_19 : (XData.WtT gT qT iT iiT x y (pre 19).1 (pre 19).2).1 = 2 ^ 19 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C17
