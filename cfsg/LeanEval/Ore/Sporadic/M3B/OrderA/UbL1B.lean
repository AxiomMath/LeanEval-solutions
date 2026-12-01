module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbL1D

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

theorem famB1 : famChk 128 3 12 idP letM1 4 XB1 Bm1 334 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B
