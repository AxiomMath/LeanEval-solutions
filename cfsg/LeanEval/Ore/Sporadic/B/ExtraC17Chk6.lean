module

public import LeanEval.Ore.Sporadic.B.ExtraC17Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C17

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hfix_1 : (mulN gT qT (fN 1) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 1)))).1 = 0 := by
  decide +kernel

theorem hfix_2 : (mulN gT qT (fN 2) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 2)))).1 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C17
