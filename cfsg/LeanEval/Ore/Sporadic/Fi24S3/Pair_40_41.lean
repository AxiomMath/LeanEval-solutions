module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_40_41
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_40_41
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_40_41
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_40_41
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_40_41
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_40_41

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_40_41 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_40_41) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_40_41) := by
  refine S3_fi23 W_40_41 G_40_41 XZ_40_41 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_40_41 ++ (liftWord W_40_41).map zl) = XZ_40_41 ++ LWL_40_41 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_40_41 top1_40_41 top2_40_41 top3_40_41 top4_40_41 top5_40_41

end CFSG.LeanEval.Ore.Fi24S3
