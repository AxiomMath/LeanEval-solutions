module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_1_2
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_1_2
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_1_2
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_1_2
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_1_2
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_1_2

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_1_2 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_1_2) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_1_2) := by
  refine S3_fi23 W_1_2 G_1_2 XZ_1_2 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_1_2 ++ (liftWord W_1_2).map zl) = XZ_1_2 ++ LWL_1_2 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_1_2 top1_1_2 top2_1_2 top3_1_2 top4_1_2 top5_1_2

end CFSG.LeanEval.Ore.Fi24S3
