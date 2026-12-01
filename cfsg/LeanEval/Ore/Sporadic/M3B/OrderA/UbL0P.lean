module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbL0D

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

theorem pairsOK0 : pairsChk 1092 1089 65520 pairs0 = true := by
  decide +kernel

theorem pair0_0 : pa pairs0 0 = 0 ∧ pb pairs0 0 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B
