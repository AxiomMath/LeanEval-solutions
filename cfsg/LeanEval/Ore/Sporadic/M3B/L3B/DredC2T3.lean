module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredD2
public import LeanEval.Ore.Sporadic.M3B.L3B.DredChk

/-! # `Dred` leaf, `k = 2`: subgroup tree and conjugator table, nodes `1536..2047` -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem chkT2_3 : ∀ i < 512, 512 * 3 + i < 2592 →
    TreeStep (stepKC gk2) wK2.length (eltAt tabK2) (dg pk2) (dg lk2) (512 * 3 + i) ∧ PermStep 2592 (eltAt tabK2) (dg mk2) (512 * 3 + i) ∧
      TabStepL 2 2592 (eltAt tabK2) (dg cj2) (dg ri2) cY1 cD4 (512 * 3 + i) := by
  decide +kernel

end CFSG.LeanEval.Ore.M
