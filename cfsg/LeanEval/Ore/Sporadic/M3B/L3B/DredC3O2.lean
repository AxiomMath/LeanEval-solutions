module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredD3
public import LeanEval.Ore.Sporadic.M3B.L3B.DredChk

/-! # `Dred` leaf, `k = 3`: orbit tree, nodes `1024..1535` -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem chkO3_2 : ∀ i < 512, 512 * 2 + i < 2560 →
    TreeStep (stepOC gcH giH) wHd.length (eltAt tabO3) (dg po3) (dg lo3) (512 * 2 + i) ∧ PermStep 2560 (eltAt tabO3) (dg mo3) (512 * 2 + i) := by
  decide +kernel

end CFSG.LeanEval.Ore.M
