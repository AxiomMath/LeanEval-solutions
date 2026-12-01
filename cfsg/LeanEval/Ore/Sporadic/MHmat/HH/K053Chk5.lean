module

public import LeanEval.Ore.Sporadic.MHmat.HH.K053Data

public section

namespace CFSG.LeanEval.Ore.M.Hmat.K053

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.M

set_option maxRecDepth 100000

theorem hb_2 : bvecT gTM qTM iTM iiTM x y fN 2 = bL 2 := by
  decide +kernel

theorem hb_3 : bvecT gTM qTM iTM iiTM x y fN 3 = bL 3 := by
  decide +kernel

end CFSG.LeanEval.Ore.M.Hmat.K053
