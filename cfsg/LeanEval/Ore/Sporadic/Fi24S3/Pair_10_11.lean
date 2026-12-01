module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_10_11
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_10_11
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_10_11
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_10_11
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_10_11
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_10_11

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_10_11 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_10_11) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_10_11) := by
  refine S3_fi23 W_10_11 G_10_11 XZ_10_11 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_10_11 ++ (liftWord W_10_11).map zl) = XZ_10_11 ++ LWL_10_11 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_10_11 top1_10_11 top2_10_11 top3_10_11 top4_10_11 top5_10_11

end CFSG.LeanEval.Ore.Fi24S3
