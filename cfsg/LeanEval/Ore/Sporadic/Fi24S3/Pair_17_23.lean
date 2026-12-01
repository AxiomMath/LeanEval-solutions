module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_17_23
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_17_23
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_17_23
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_17_23
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_17_23
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_17_23

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_17_23 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_17_23) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_17_23) := by
  refine S3_fi23 W_17_23 G_17_23 XZ_17_23 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_17_23 ++ (liftWord W_17_23).map zl) = XZ_17_23 ++ LWL_17_23 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_17_23 top1_17_23 top2_17_23 top3_17_23 top4_17_23 top5_17_23

end CFSG.LeanEval.Ore.Fi24S3
