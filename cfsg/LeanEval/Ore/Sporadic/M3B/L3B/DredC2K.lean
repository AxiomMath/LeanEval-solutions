module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredD2
public import LeanEval.Ore.Sporadic.M3B.L3B.DredChk

/-! # `Dred` leaf, `k = 2`: generators of `K_2` and tree roots -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem genK2_ok : GenK wK2 wA2 gk2 := by decide +kernel

theorem rootO2 : eltAt tabO2 0 = Wc wA2 := by decide +kernel

theorem rootK2 : eltAt tabK2 0 = cId := by decide +kernel

end CFSG.LeanEval.Ore.M
