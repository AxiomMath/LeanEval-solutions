module

public import LeanEval.Ore.Sporadic.B.ExtraC3Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C3

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hred_21 : (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed 21)) (2 ^ 21, false)) (invN gT qT (eRed 21))).1 = (XData.uprodT gT qT uN (aRed 21)).1 := by
  decide +kernel

theorem hb_0 : bvecT gT qT iT iiT x y fN 0 = bL 0 := by
  decide +kernel

theorem hb_1 : bvecT gT qT iT iiT x y fN 1 = bL 1 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C3
