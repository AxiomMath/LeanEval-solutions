module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbL2D

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

theorem famA2 : famChk 128 3 12 idP letM2 4 XA2 Am2 359 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B
