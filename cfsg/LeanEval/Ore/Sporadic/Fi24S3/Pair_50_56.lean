module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_50_56
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_50_56
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_50_56
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_50_56
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_50_56
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_50_56

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_50_56 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_50_56) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_50_56) := by
  refine S3_fi23 W_50_56 G_50_56 XZ_50_56 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_50_56 ++ (liftWord W_50_56).map zl) = XZ_50_56 ++ LWL_50_56 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_50_56 top1_50_56 top2_50_56 top3_50_56 top4_50_56 top5_50_56

end CFSG.LeanEval.Ore.Fi24S3
