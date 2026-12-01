module

public import LeanEval.Ore.Sporadic.B.ExtraC10Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C10

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hb_3 : bvecT gT qT iT iiT x y fN 3 = bL 3 := by
  decide +kernel

theorem hb_4 : bvecT gT qT iT iiT x y fN 4 = bL 4 := by
  decide +kernel

theorem hb_5 : bvecT gT qT iT iiT x y fN 5 = bL 5 := by
  decide +kernel

theorem hw₁' : XData.WtT gT qT iT iiT x y w₁.1 w₁.2 = XData.uprodT gT qT uN bL := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C10
