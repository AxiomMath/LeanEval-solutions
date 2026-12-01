module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbL3D

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

theorem famA3 : famChk 128 3 12 idP letM3 4 XA3 Am3 2 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B
