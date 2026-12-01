module

public import LeanEval.Ore.Sporadic.B.ExtraC17Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C17

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hpre_20 : (XData.WtT gT qT iT iiT x y (pre 20).1 (pre 20).2).1 = 2 ^ 20 := by
  decide +kernel

theorem hpre_21 : (XData.WtT gT qT iT iiT x y (pre 21).1 (pre 21).2).1 = 2 ^ 21 := by
  decide +kernel

theorem hfix_0 : (mulN gT qT (fN 0) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 0)))).1 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C17
