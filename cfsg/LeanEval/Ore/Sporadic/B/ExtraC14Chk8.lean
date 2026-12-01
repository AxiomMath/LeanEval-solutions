module

public import LeanEval.Ore.Sporadic.B.ExtraC14Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C14

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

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

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C14
