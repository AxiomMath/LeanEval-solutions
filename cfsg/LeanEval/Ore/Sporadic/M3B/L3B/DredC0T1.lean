module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredD0
public import LeanEval.Ore.Sporadic.M3B.L3B.DredChk

/-! # `Dred` leaf, `k = 0`: subgroup tree and conjugator table, nodes `512..863` -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem chkT0_1 : ∀ i < 512, 512 * 1 + i < 864 →
    TreeStep (stepKC gk0) wK0.length (eltAt tabK0) (dg pk0) (dg lk0) (512 * 1 + i) ∧ PermStep 864 (eltAt tabK0) (dg mk0) (512 * 1 + i) ∧
      TabStepL 0 864 (eltAt tabK0) (dg cj0) (dg ri0) cY1 cD4 (512 * 1 + i) := by
  decide +kernel

end CFSG.LeanEval.Ore.M
