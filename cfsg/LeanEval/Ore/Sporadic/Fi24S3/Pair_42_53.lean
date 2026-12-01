module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_42_53
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_42_53
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_42_53
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_42_53
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_42_53
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_42_53

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_42_53 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_42_53) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_42_53) := by
  refine S3_fi23 W_42_53 G_42_53 XZ_42_53 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_42_53 ++ (liftWord W_42_53).map zl) = XZ_42_53 ++ LWL_42_53 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_42_53 top1_42_53 top2_42_53 top3_42_53 top4_42_53 top5_42_53

end CFSG.LeanEval.Ore.Fi24S3
