module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_25_30
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_25_30
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_25_30
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_25_30
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_25_30
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_25_30

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_25_30 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_25_30) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_25_30) := by
  refine S3_fi23 W_25_30 G_25_30 XZ_25_30 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_25_30 ++ (liftWord W_25_30).map zl) = XZ_25_30 ++ LWL_25_30 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_25_30 top1_25_30 top2_25_30 top3_25_30 top4_25_30 top5_25_30

end CFSG.LeanEval.Ore.Fi24S3
