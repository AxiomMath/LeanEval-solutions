module

public import LeanEval.Ore.Sporadic.B.ExtraC17Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C17

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hred_3 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 3)) (2 ^ 3, false)) (invN gT qT (eRed 3))).1 = (XData.uprodT gT qT uN (aRed 3)).1 := by
  decide +kernel

theorem hred_4 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 4)) (2 ^ 4, false)) (invN gT qT (eRed 4))).1 = (XData.uprodT gT qT uN (aRed 4)).1 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C17
