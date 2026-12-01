module

public import LeanEval.Ore.Sporadic.B.ExtraC3Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C3

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hb_14 : bvecT gT qT iT iiT x y fN 14 = bL 14 := by
  decide +kernel

theorem hb_15 : bvecT gT qT iT iiT x y fN 15 = bL 15 := by
  decide +kernel

theorem hw₁' : XData.WtT gT qT iT iiT x y w₁.1 w₁.2 = XData.uprodT gT qT uN bL := by
  decide +kernel

theorem hw₂' : XData.WtT gT qT iT iiT x y w₂.1 w₂.2 =
    mulN gT qT (XData.uprodT gT qT uN bL) (0, true) := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C3
