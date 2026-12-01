module

public import LeanEval.Ore.Sporadic.B.ExtraC3Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C3

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hfix_13 : (mulN gT qT (fN 13) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 13)))).1 = 0 := by
  decide +kernel

theorem hfix_14 : (mulN gT qT (fN 14) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 14)))).1 = 0 := by
  decide +kernel

theorem hfix_15 : (mulN gT qT (fN 15) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 15)))).1 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C3
