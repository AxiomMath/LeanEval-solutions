module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_38_42
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_38_42
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_38_42
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_38_42
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_38_42
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_38_42

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_38_42 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_38_42) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_38_42) := by
  refine S3_fi23 W_38_42 G_38_42 XZ_38_42 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_38_42 ++ (liftWord W_38_42).map zl) = XZ_38_42 ++ LWL_38_42 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_38_42 top1_38_42 top2_38_42 top3_38_42 top4_38_42 top5_38_42

end CFSG.LeanEval.Ore.Fi24S3
