module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_2_3
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_2_3
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_2_3
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_2_3
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_2_3
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_2_3

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_2_3 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_2_3) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_2_3) := by
  refine S3_fi23 W_2_3 G_2_3 XZ_2_3 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_2_3 ++ (liftWord W_2_3).map zl) = XZ_2_3 ++ LWL_2_3 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_2_3 top1_2_3 top2_2_3 top3_2_3 top4_2_3 top5_2_3

end CFSG.LeanEval.Ore.Fi24S3
