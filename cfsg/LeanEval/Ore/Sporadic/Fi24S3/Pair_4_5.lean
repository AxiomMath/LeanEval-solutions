module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_4_5
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_4_5
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_4_5
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_4_5
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_4_5
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_4_5

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_4_5 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_4_5) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_4_5) := by
  refine S3_fi23 W_4_5 G_4_5 XZ_4_5 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_4_5 ++ (liftWord W_4_5).map zl) = XZ_4_5 ++ LWL_4_5 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_4_5 top1_4_5 top2_4_5 top3_4_5 top4_4_5 top5_4_5

end CFSG.LeanEval.Ore.Fi24S3
