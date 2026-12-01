module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbL1D

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

theorem pairsOK1 : pairsChk 1364 334 12672 pairs1 = true := by
  decide +kernel

theorem pair0_1 : pa pairs1 0 = 0 ∧ pb pairs1 0 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B
