module

public import LeanEval.Ore.Sporadic.B.ExtraD17Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D17

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hfix_0 : (mulN gT qT (fN 0) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 0)))).1 = 0 := by
  decide +kernel

theorem hfix_1 : (mulN gT qT (fN 1) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 1)))).1 = 0 := by
  decide +kernel

theorem hfix_2 : (mulN gT qT (fN 2) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 2)))).1 = 0 := by
  decide +kernel

theorem hfix_3 : (mulN gT qT (fN 3) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 3)))).1 = 0 := by
  decide +kernel

theorem hred_0 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 0)) (2 ^ 0, false)) (invN gT qT (eRed 0))).1 = (XData.uprodT gT qT uN (aRed 0)).1 := by
  decide +kernel

theorem hred_1 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 1)) (2 ^ 1, false)) (invN gT qT (eRed 1))).1 = (XData.uprodT gT qT uN (aRed 1)).1 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D17
