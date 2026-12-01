module

public import LeanEval.Ore.Sporadic.B.ExtraC10Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C10

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hfix_4 : (mulN gT qT (fN 4) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 4)))).1 = 0 := by
  decide +kernel

theorem hfix_5 : (mulN gT qT (fN 5) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 5)))).1 = 0 := by
  decide +kernel

theorem hred_0 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 0)) (2 ^ 0, false)) (invN gT qT (eRed 0))).1 = (XData.uprodT gT qT uN (aRed 0)).1 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C10
