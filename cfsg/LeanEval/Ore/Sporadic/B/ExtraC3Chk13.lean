module

public import LeanEval.Ore.Sporadic.B.ExtraC3Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C3

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hred_12 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 12)) (2 ^ 12, false)) (invN gT qT (eRed 12))).1 = (XData.uprodT gT qT uN (aRed 12)).1 := by
  decide +kernel

theorem hred_13 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 13)) (2 ^ 13, false)) (invN gT qT (eRed 13))).1 = (XData.uprodT gT qT uN (aRed 13)).1 := by
  decide +kernel

theorem hred_14 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 14)) (2 ^ 14, false)) (invN gT qT (eRed 14))).1 = (XData.uprodT gT qT uN (aRed 14)).1 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C3
