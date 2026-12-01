module

public import LeanEval.Ore.Sporadic.B.ExtraC6Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C6

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hfix_9 : (mulN gT qT (fN 9) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 9)))).1 = 0 := by
  decide +kernel

theorem hred_0 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 0)) (2 ^ 0, false)) (invN gT qT (eRed 0))).1 = (XData.uprodT gT qT uN (aRed 0)).1 := by
  decide +kernel

theorem hred_1 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 1)) (2 ^ 1, false)) (invN gT qT (eRed 1))).1 = (XData.uprodT gT qT uN (aRed 1)).1 := by
  decide +kernel

theorem hred_2 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 2)) (2 ^ 2, false)) (invN gT qT (eRed 2))).1 = (XData.uprodT gT qT uN (aRed 2)).1 := by
  decide +kernel

theorem hred_3 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 3)) (2 ^ 3, false)) (invN gT qT (eRed 3))).1 = (XData.uprodT gT qT uN (aRed 3)).1 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C6
