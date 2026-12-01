module

public import LeanEval.Ore.Sporadic.B.ExtraC17Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C17

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hred_15 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 15)) (2 ^ 15, false)) (invN gT qT (eRed 15))).1 = (XData.uprodT gT qT uN (aRed 15)).1 := by
  decide +kernel

theorem hred_16 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 16)) (2 ^ 16, false)) (invN gT qT (eRed 16))).1 = (XData.uprodT gT qT uN (aRed 16)).1 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C17
