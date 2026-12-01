module

public import LeanEval.Ore.Sporadic.B.ExtraC2Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C2

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hred_7 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 7)) (2 ^ 7, false)) (invN gT qT (eRed 7))).1 = (XData.uprodT gT qT uN (aRed 7)).1 := by
  decide +kernel

theorem hred_8 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 8)) (2 ^ 8, false)) (invN gT qT (eRed 8))).1 = (XData.uprodT gT qT uN (aRed 8)).1 := by
  decide +kernel

theorem hred_9 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 9)) (2 ^ 9, false)) (invN gT qT (eRed 9))).1 = (XData.uprodT gT qT uN (aRed 9)).1 := by
  decide +kernel

theorem hred_10 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 10)) (2 ^ 10, false)) (invN gT qT (eRed 10))).1 = (XData.uprodT gT qT uN (aRed 10)).1 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C2
