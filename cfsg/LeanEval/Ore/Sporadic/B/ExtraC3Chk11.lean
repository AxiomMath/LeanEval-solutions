module

public import LeanEval.Ore.Sporadic.B.ExtraC3Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C3

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hred_6 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 6)) (2 ^ 6, false)) (invN gT qT (eRed 6))).1 = (XData.uprodT gT qT uN (aRed 6)).1 := by
  decide +kernel

theorem hred_7 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 7)) (2 ^ 7, false)) (invN gT qT (eRed 7))).1 = (XData.uprodT gT qT uN (aRed 7)).1 := by
  decide +kernel

theorem hred_8 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 8)) (2 ^ 8, false)) (invN gT qT (eRed 8))).1 = (XData.uprodT gT qT uN (aRed 8)).1 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C3
