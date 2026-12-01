module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredD0
public import LeanEval.Ore.Sporadic.M3B.L3B.DredChk

/-! # `Dred` leaf, `k = 0`: orbit tree, nodes `7168..7679` -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem chkO0_14 : ∀ i < 512, 512 * 14 + i < 7680 →
    TreeStep (stepOC gcH giH) wHd.length (eltAt tabO0) (dg po0) (dg lo0) (512 * 14 + i) ∧ PermStep 7680 (eltAt tabO0) (dg mo0) (512 * 14 + i) := by
  decide +kernel

end CFSG.LeanEval.Ore.M
