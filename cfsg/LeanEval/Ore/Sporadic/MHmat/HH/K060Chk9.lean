module

public import LeanEval.Ore.Sporadic.MHmat.HH.K060Data

public section

namespace CFSG.LeanEval.Ore.M.Hmat.K060

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.M

set_option maxRecDepth 100000

theorem hb_10 : bvecT gTM qTM iTM iiTM x y fN 10 = bL 10 := by
  decide +kernel

theorem hb_11 : bvecT gTM qTM iTM iiTM x y fN 11 = bL 11 := by
  decide +kernel

end CFSG.LeanEval.Ore.M.Hmat.K060
