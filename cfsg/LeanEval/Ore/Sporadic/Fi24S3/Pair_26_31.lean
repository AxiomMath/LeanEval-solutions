module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_26_31
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_26_31
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_26_31
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_26_31
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_26_31
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_26_31

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_26_31 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_26_31) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_26_31) := by
  refine S3_fi23 W_26_31 G_26_31 XZ_26_31 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_26_31 ++ (liftWord W_26_31).map zl) = XZ_26_31 ++ LWL_26_31 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_26_31 top1_26_31 top2_26_31 top3_26_31 top4_26_31 top5_26_31

end CFSG.LeanEval.Ore.Fi24S3
