module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredD3
public import LeanEval.Ore.Sporadic.M3B.L3B.DredChk

/-! # `Dred` leaf, `k = 3`: generators of `K_3` and tree roots -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem genK3_ok : GenK wK3 wA3 gk3 := by decide +kernel

theorem rootO3 : eltAt tabO3 0 = Wc wA3 := by decide +kernel

theorem rootK3 : eltAt tabK3 0 = cId := by decide +kernel

end CFSG.LeanEval.Ore.M
