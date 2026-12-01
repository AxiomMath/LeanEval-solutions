module

public import LeanEval.Ore.Sporadic.B.ExtraD34Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D34

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hred_17 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 17)) (2 ^ 17, false)) (invN gT qT (eRed 17))).1 = (XData.uprodT gT qT uN (aRed 17)).1 := by
  decide +kernel

theorem hred_18 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 18)) (2 ^ 18, false)) (invN gT qT (eRed 18))).1 = (XData.uprodT gT qT uN (aRed 18)).1 := by
  decide +kernel

theorem hred_19 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 19)) (2 ^ 19, false)) (invN gT qT (eRed 19))).1 = (XData.uprodT gT qT uN (aRed 19)).1 := by
  decide +kernel

theorem hred_20 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 20)) (2 ^ 20, false)) (invN gT qT (eRed 20))).1 = (XData.uprodT gT qT uN (aRed 20)).1 := by
  decide +kernel

theorem hred_21 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 21)) (2 ^ 21, false)) (invN gT qT (eRed 21))).1 = (XData.uprodT gT qT uN (aRed 21)).1 := by
  decide +kernel

theorem hb_0 : bvecT gT qT iT iiT x y fN 0 = bL 0 := by
  decide +kernel

theorem hb_1 : bvecT gT qT iT iiT x y fN 1 = bL 1 := by
  decide +kernel

theorem hb_2 : bvecT gT qT iT iiT x y fN 2 = bL 2 := by
  decide +kernel

theorem hb_3 : bvecT gT qT iT iiT x y fN 3 = bL 3 := by
  decide +kernel

theorem hw₁' : XData.WtT gT qT iT iiT x y w₁.1 w₁.2 = XData.uprodT gT qT uN bL := by
  decide +kernel

theorem hw₂' : XData.WtT gT qT iT iiT x y w₂.1 w₂.2 =
    mulN gT qT (XData.uprodT gT qT uN bL) (0, true) := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D34
