module

public import LeanEval.Ore.Sporadic.B.ExtraC17Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C17

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hred_5 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 5)) (2 ^ 5, false)) (invN gT qT (eRed 5))).1 = (XData.uprodT gT qT uN (aRed 5)).1 := by
  decide +kernel

theorem hred_6 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 6)) (2 ^ 6, false)) (invN gT qT (eRed 6))).1 = (XData.uprodT gT qT uN (aRed 6)).1 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C17
