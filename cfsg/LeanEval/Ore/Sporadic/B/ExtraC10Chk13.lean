module

public import LeanEval.Ore.Sporadic.B.ExtraC10Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C10

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hb_0 : bvecT gT qT iT iiT x y fN 0 = bL 0 := by
  decide +kernel

theorem hb_1 : bvecT gT qT iT iiT x y fN 1 = bL 1 := by
  decide +kernel

theorem hb_2 : bvecT gT qT iT iiT x y fN 2 = bL 2 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C10
