module

public import LeanEval.Ore.Sporadic.MHmat.HH.K005Data

public section

namespace CFSG.LeanEval.Ore.M.Hmat.K005

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.M

set_option maxRecDepth 100000

theorem hb_8 : bvecT gTM qTM iTM iiTM x y fN 8 = bL 8 := by
  decide +kernel

theorem hb_9 : bvecT gTM qTM iTM iiTM x y fN 9 = bL 9 := by
  decide +kernel

end CFSG.LeanEval.Ore.M.Hmat.K005
