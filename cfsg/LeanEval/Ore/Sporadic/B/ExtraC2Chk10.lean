module

public import LeanEval.Ore.Sporadic.B.ExtraC2Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C2

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hred_15 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 15)) (2 ^ 15, false)) (invN gT qT (eRed 15))).1 = (XData.uprodT gT qT uN (aRed 15)).1 := by
  decide +kernel

theorem hred_16 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 16)) (2 ^ 16, false)) (invN gT qT (eRed 16))).1 = (XData.uprodT gT qT uN (aRed 16)).1 := by
  decide +kernel

theorem hred_17 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 17)) (2 ^ 17, false)) (invN gT qT (eRed 17))).1 = (XData.uprodT gT qT uN (aRed 17)).1 := by
  decide +kernel

theorem hred_18 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 18)) (2 ^ 18, false)) (invN gT qT (eRed 18))).1 = (XData.uprodT gT qT uN (aRed 18)).1 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C2
