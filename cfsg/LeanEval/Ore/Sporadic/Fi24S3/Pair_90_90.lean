module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_90_90
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_90_90
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_90_90
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_90_90
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_90_90
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_90_90

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_90_90 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_90_90) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_90_90) := by
  refine S3_fi23 W_90_90 G_90_90 XZ_90_90 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_90_90 ++ (liftWord W_90_90).map zl) = XZ_90_90 ++ LWL_90_90 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_90_90 top1_90_90 top2_90_90 top3_90_90 top4_90_90 top5_90_90

end CFSG.LeanEval.Ore.Fi24S3
