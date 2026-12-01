module

public import LeanEval.Ore.Sporadic.B.ExtraD17Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D17

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hred_2 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 2)) (2 ^ 2, false)) (invN gT qT (eRed 2))).1 = (XData.uprodT gT qT uN (aRed 2)).1 := by
  decide +kernel

theorem hred_3 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 3)) (2 ^ 3, false)) (invN gT qT (eRed 3))).1 = (XData.uprodT gT qT uN (aRed 3)).1 := by
  decide +kernel

theorem hred_4 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 4)) (2 ^ 4, false)) (invN gT qT (eRed 4))).1 = (XData.uprodT gT qT uN (aRed 4)).1 := by
  decide +kernel

theorem hred_5 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 5)) (2 ^ 5, false)) (invN gT qT (eRed 5))).1 = (XData.uprodT gT qT uN (aRed 5)).1 := by
  decide +kernel

theorem hred_6 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 6)) (2 ^ 6, false)) (invN gT qT (eRed 6))).1 = (XData.uprodT gT qT uN (aRed 6)).1 := by
  decide +kernel

theorem hred_7 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 7)) (2 ^ 7, false)) (invN gT qT (eRed 7))).1 = (XData.uprodT gT qT uN (aRed 7)).1 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D17
