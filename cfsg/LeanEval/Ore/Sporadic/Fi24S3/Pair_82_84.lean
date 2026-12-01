module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_82_84
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_82_84
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_82_84
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_82_84
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_82_84
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_82_84

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_82_84 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_82_84) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_82_84) := by
  refine S3_fi23 W_82_84 G_82_84 XZ_82_84 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_82_84 ++ (liftWord W_82_84).map zl) = XZ_82_84 ++ LWL_82_84 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_82_84 top1_82_84 top2_82_84 top3_82_84 top4_82_84 top5_82_84

end CFSG.LeanEval.Ore.Fi24S3
