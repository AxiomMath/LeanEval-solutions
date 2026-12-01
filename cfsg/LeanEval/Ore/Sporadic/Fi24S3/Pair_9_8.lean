module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_9_8
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_9_8
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_9_8
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_9_8
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_9_8
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_9_8

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_9_8 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_9_8) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_9_8) := by
  refine S3_fi23 W_9_8 G_9_8 XZ_9_8 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_9_8 ++ (liftWord W_9_8).map zl) = XZ_9_8 ++ LWL_9_8 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_9_8 top1_9_8 top2_9_8 top3_9_8 top4_9_8 top5_9_8

end CFSG.LeanEval.Ore.Fi24S3
