module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredD0
public import LeanEval.Ore.Sporadic.M3B.L3B.DredChk

/-! # `Dred` leaf, `k = 0`: generators of `K_0` and tree roots -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem genK0_ok : GenK wK0 wA0 gk0 := by decide +kernel

theorem rootO0 : eltAt tabO0 0 = Wc wA0 := by decide +kernel

theorem rootK0 : eltAt tabK0 0 = cId := by decide +kernel

end CFSG.LeanEval.Ore.M
