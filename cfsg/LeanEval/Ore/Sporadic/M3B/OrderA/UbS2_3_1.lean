module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbPL

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

@[expose] def H2_3_1 : ℕ := 0x1000b500000000e200001000e40000000112000000000600000000ad000000013900001000d8000000004d0000000140

theorem sw2_3_1 : sweep 128 3 12 idP PL 2 1 (letM2.getD 3 0) 10 350 H2_3_1 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B
