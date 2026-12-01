module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbPL

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

@[expose] def H2_0_1 : ℕ := 0x160000000066000020016100000000240000100088000000003e0000100050000010011b000020008b0000200148

theorem sw2_0_1 : sweep 128 3 12 idP PL 2 1 (letM2.getD 0 0) 10 350 H2_0_1 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B
