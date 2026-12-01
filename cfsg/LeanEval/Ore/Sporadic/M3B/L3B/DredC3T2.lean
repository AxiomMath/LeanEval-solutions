module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredD3
public import LeanEval.Ore.Sporadic.M3B.L3B.DredChk

/-! # `Dred` leaf, `k = 3`: subgroup tree and conjugator table, nodes `1024..1535` -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem chkT3_2 : ∀ i < 512, 512 * 2 + i < 2592 →
    TreeStep (stepKC gk3) wK3.length (eltAt tabK3) (dg pk3) (dg lk3) (512 * 2 + i) ∧ PermStep 2592 (eltAt tabK3) (dg mk3) (512 * 2 + i) ∧
      TabStepL 3 2592 (eltAt tabK3) (dg cj3) (dg ri3) cY1 cD4 (512 * 2 + i) := by
  decide +kernel

end CFSG.LeanEval.Ore.M
