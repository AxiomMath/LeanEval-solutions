module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_1_1
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_1_1
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_1_1
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_1_1
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_1_1
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_1_1

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_1_1 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_1_1) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_1_1) := by
  refine S3_fi23 W_1_1 G_1_1 XZ_1_1 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_1_1 ++ (liftWord W_1_1).map zl) = XZ_1_1 ++ LWL_1_1 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_1_1 top1_1_1 top2_1_1 top3_1_1 top4_1_1 top5_1_1

end CFSG.LeanEval.Ore.Fi24S3
