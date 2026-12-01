module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_23_28
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_23_28
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_23_28
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_23_28
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_23_28
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_23_28

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_23_28 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_23_28) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_23_28) := by
  refine S3_fi23 W_23_28 G_23_28 XZ_23_28 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_23_28 ++ (liftWord W_23_28).map zl) = XZ_23_28 ++ LWL_23_28 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_23_28 top1_23_28 top2_23_28 top3_23_28 top4_23_28 top5_23_28

end CFSG.LeanEval.Ore.Fi24S3
