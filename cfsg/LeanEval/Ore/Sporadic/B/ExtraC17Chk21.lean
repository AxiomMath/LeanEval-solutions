module

public import LeanEval.Ore.Sporadic.B.ExtraC17Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C17

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hb_3 : bvecT gT qT iT iiT x y fN 3 = bL 3 := by
  decide +kernel

theorem hb_4 : bvecT gT qT iT iiT x y fN 4 = bL 4 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C17
