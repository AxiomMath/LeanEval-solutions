module

public import LeanEval.Ore.Sporadic.B.ExtraC3Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C3

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hfix_7 : (mulN gT qT (fN 7) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 7)))).1 = 0 := by
  decide +kernel

theorem hfix_8 : (mulN gT qT (fN 8) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 8)))).1 = 0 := by
  decide +kernel

theorem hfix_9 : (mulN gT qT (fN 9) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 9)))).1 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C3
