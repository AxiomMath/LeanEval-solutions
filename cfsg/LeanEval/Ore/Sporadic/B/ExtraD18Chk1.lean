module

public import LeanEval.Ore.Sporadic.B.ExtraD18Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D18

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hpre_20 : (XData.WtT gT qT iT iiT x y (pre 20).1 (pre 20).2).1 = 2 ^ 20 := by
  decide +kernel

theorem hpre_21 : (XData.WtT gT qT iT iiT x y (pre 21).1 (pre 21).2).1 = 2 ^ 21 := by
  decide +kernel

theorem hfix_0 : (mulN gT qT (fN 0) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 0)))).1 = 0 := by
  decide +kernel

theorem hfix_1 : (mulN gT qT (fN 1) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 1)))).1 = 0 := by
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

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D18
