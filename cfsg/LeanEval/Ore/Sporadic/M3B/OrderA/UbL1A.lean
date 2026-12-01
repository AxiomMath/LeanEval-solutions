module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbL1D

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

theorem famA1 : famChk 128 3 12 idP letM1 4 XA1 Am1 1364 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B
