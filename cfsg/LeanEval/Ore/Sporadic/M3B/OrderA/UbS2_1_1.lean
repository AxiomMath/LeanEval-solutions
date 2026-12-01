module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbPL

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

set_option maxRecDepth 400000

@[expose] def H2_1_1 : ℕ := 0x15000020014500001000300000200007000010014f000000003d000010004f0000100098000000002000002000b9

theorem sw2_1_1 : sweep 128 3 12 idP PL 2 1 (letM2.getD 1 0) 10 350 H2_1_1 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B
