module

public import LeanEval.Ore.Sporadic.B.ExtraC6Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C6

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hb_7 : bvecT gT qT iT iiT x y fN 7 = bL 7 := by
  decide +kernel

theorem hb_8 : bvecT gT qT iT iiT x y fN 8 = bL 8 := by
  decide +kernel

theorem hb_9 : bvecT gT qT iT iiT x y fN 9 = bL 9 := by
  decide +kernel

theorem hw₁' : XData.WtT gT qT iT iiT x y w₁.1 w₁.2 = XData.uprodT gT qT uN bL := by
  decide +kernel

theorem hw₂' : XData.WtT gT qT iT iiT x y w₂.1 w₂.2 =
    mulN gT qT (XData.uprodT gT qT uN bL) (0, true) := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C6
