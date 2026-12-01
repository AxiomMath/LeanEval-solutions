module

public import LeanEval.Ore.Sporadic.B.ExtraC2Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C2

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hfix_9 : (mulN gT qT (fN 9) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 9)))).1 = 0 := by
  decide +kernel

theorem hfix_10 : (mulN gT qT (fN 10) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 10)))).1 = 0 := by
  decide +kernel

theorem hfix_11 : (mulN gT qT (fN 11) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 11)))).1 = 0 := by
  decide +kernel

theorem hfix_12 : (mulN gT qT (fN 12) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 12)))).1 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C2
