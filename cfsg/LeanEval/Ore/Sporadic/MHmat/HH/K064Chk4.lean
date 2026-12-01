module

public import LeanEval.Ore.Sporadic.MHmat.HH.K064Data

public section

namespace CFSG.LeanEval.Ore.M.Hmat.K064

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.M

set_option maxRecDepth 100000

theorem hb_0 : bvecT gTM qTM iTM iiTM x y fN 0 = bL 0 := by
  decide +kernel

theorem hb_1 : bvecT gTM qTM iTM iiTM x y fN 1 = bL 1 := by
  decide +kernel

end CFSG.LeanEval.Ore.M.Hmat.K064
