module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredD1
public import LeanEval.Ore.Sporadic.M3B.L3B.DredChk

/-! # `Dred` leaf, `k = 1`: orbit tree, nodes `512..959` -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem chkO1_1 : ∀ i < 512, 512 * 1 + i < 960 →
    TreeStep (stepOC gcH giH) wHd.length (eltAt tabO1) (dg po1) (dg lo1) (512 * 1 + i) ∧ PermStep 960 (eltAt tabO1) (dg mo1) (512 * 1 + i) := by
  decide +kernel

end CFSG.LeanEval.Ore.M
