module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredD1
public import LeanEval.Ore.Sporadic.M3B.L3B.DredChk

/-! # `Dred` leaf, `k = 1`: subgroup tree and conjugator table, nodes `5632..6143` -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem chkT1_11 : ∀ i < 512, 512 * 11 + i < 6912 →
    TreeStep (stepKC gk1) wK1.length (eltAt tabK1) (dg pk1) (dg lk1) (512 * 11 + i) ∧ PermStep 6912 (eltAt tabK1) (dg mk1) (512 * 11 + i) ∧
      TabStepL 1 6912 (eltAt tabK1) (dg cj1) (dg ri1) cY1 cD4 (512 * 11 + i) := by
  decide +kernel

end CFSG.LeanEval.Ore.M
