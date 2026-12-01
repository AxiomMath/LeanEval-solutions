module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredD2
public import LeanEval.Ore.Sporadic.M3B.L3B.DredChk

/-! # `Dred` leaf, `k = 2`: orbit tree, nodes `1536..2047` -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem chkO2_3 : ∀ i < 512, 512 * 3 + i < 2560 →
    TreeStep (stepOC gcH giH) wHd.length (eltAt tabO2) (dg po2) (dg lo2) (512 * 3 + i) ∧ PermStep 2560 (eltAt tabO2) (dg mo2) (512 * 3 + i) := by
  decide +kernel

end CFSG.LeanEval.Ore.M
