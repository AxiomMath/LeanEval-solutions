module

public import LeanEval.Ore.Sporadic.B.ExtraC17Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C17

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hred_19 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 19)) (2 ^ 19, false)) (invN gT qT (eRed 19))).1 = (XData.uprodT gT qT uN (aRed 19)).1 := by
  decide +kernel

theorem hred_20 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 20)) (2 ^ 20, false)) (invN gT qT (eRed 20))).1 = (XData.uprodT gT qT uN (aRed 20)).1 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C17
