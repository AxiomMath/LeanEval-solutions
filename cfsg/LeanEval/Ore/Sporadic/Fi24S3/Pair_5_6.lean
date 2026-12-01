module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_5_6
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_5_6
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_5_6
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_5_6
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_5_6
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_5_6

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_5_6 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_5_6) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_5_6) := by
  refine S3_fi23 W_5_6 G_5_6 XZ_5_6 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_5_6 ++ (liftWord W_5_6).map zl) = XZ_5_6 ++ LWL_5_6 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_5_6 top1_5_6 top2_5_6 top3_5_6 top4_5_6 top5_5_6

end CFSG.LeanEval.Ore.Fi24S3
