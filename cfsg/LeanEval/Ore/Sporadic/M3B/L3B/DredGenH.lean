module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredH

/-! # `Dred` leaf: the generators of `H` -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem genH_ok : GenH wHd gcH giH := by decide +kernel

end CFSG.LeanEval.Ore.M
