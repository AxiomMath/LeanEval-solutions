module

public import LeanEval.Ore.Sporadic.B.ExtraC3Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C3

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

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C3
