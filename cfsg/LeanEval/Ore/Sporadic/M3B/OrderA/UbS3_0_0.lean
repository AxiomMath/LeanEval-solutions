module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbPL

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

@[expose] def H3_0_0 : ℕ := 0x200001

theorem sw3_0_0 : sweep 128 3 12 idP PL 3 0 (letM3.getD 0 0) 3 0 H3_0_0 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B
