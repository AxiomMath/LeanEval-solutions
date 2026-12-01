module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_8_9
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_8_9
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_8_9
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_8_9
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_8_9
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_8_9

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_8_9 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_8_9) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_8_9) := by
  refine S3_fi23 W_8_9 G_8_9 XZ_8_9 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_8_9 ++ (liftWord W_8_9).map zl) = XZ_8_9 ++ LWL_8_9 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_8_9 top1_8_9 top2_8_9 top3_8_9 top4_8_9 top5_8_9

end CFSG.LeanEval.Ore.Fi24S3
