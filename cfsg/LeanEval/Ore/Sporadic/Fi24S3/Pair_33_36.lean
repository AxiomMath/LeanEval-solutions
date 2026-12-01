module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_33_36
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_33_36
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_33_36
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_33_36
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_33_36
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_33_36

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_33_36 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_33_36) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_33_36) := by
  refine S3_fi23 W_33_36 G_33_36 XZ_33_36 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_33_36 ++ (liftWord W_33_36).map zl) = XZ_33_36 ++ LWL_33_36 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_33_36 top1_33_36 top2_33_36 top3_33_36 top4_33_36 top5_33_36

end CFSG.LeanEval.Ore.Fi24S3
