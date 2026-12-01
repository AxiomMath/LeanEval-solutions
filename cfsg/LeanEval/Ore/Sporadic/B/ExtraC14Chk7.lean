module

public import LeanEval.Ore.Sporadic.B.ExtraC14Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C14

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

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

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C14
