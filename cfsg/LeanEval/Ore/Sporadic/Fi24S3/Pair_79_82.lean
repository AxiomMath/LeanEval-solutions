module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_79_82
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_79_82
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_79_82
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_79_82
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_79_82
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_79_82

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_79_82 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_79_82) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_79_82) := by
  refine S3_fi23 W_79_82 G_79_82 XZ_79_82 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_79_82 ++ (liftWord W_79_82).map zl) = XZ_79_82 ++ LWL_79_82 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_79_82 top1_79_82 top2_79_82 top3_79_82 top4_79_82 top5_79_82

end CFSG.LeanEval.Ore.Fi24S3
