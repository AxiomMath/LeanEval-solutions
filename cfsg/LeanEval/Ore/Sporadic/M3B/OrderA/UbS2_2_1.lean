module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbPL

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

@[expose] def H2_2_1 : ℕ := 0x20015e000010002c00000000b6000020013e00002000a9000020002d000010015c00000000df000010000c000020013a

theorem sw2_2_1 : sweep 128 3 12 idP PL 2 1 (letM2.getD 2 0) 10 350 H2_2_1 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B
