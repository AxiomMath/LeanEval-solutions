module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_3_4
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_3_4
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_3_4
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_3_4
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_3_4
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_3_4

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_3_4 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_3_4) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_3_4) := by
  refine S3_fi23 W_3_4 G_3_4 XZ_3_4 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_3_4 ++ (liftWord W_3_4).map zl) = XZ_3_4 ++ LWL_3_4 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_3_4 top1_3_4 top2_3_4 top3_3_4 top4_3_4 top5_3_4

end CFSG.LeanEval.Ore.Fi24S3
