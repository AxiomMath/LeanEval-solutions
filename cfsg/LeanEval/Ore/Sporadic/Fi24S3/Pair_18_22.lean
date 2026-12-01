module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_18_22
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_18_22
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_18_22
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_18_22
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_18_22
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_18_22

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_18_22 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_18_22) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_18_22) := by
  refine S3_fi23 W_18_22 G_18_22 XZ_18_22 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_18_22 ++ (liftWord W_18_22).map zl) = XZ_18_22 ++ LWL_18_22 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_18_22 top1_18_22 top2_18_22 top3_18_22 top4_18_22 top5_18_22

end CFSG.LeanEval.Ore.Fi24S3
