module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredD1
public import LeanEval.Ore.Sporadic.M3B.L3B.DredChk

/-! # `Dred` leaf, `k = 1`: generators of `K_1` and tree roots -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem genK1_ok : GenK wK1 wA1 gk1 := by decide +kernel

theorem rootO1 : eltAt tabO1 0 = Wc wA1 := by decide +kernel

theorem rootK1 : eltAt tabK1 0 = cId := by decide +kernel

end CFSG.LeanEval.Ore.M
