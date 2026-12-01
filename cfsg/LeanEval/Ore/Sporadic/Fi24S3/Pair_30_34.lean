module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_30_34
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_30_34
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_30_34
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_30_34
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_30_34
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_30_34

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_30_34 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_30_34) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_30_34) := by
  refine S3_fi23 W_30_34 G_30_34 XZ_30_34 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_30_34 ++ (liftWord W_30_34).map zl) = XZ_30_34 ++ LWL_30_34 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_30_34 top1_30_34 top2_30_34 top3_30_34 top4_30_34 top5_30_34

end CFSG.LeanEval.Ore.Fi24S3
