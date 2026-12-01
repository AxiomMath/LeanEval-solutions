module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_40_49
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_40_49
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_40_49
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_40_49
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_40_49
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_40_49

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_40_49 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_40_49) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_40_49) := by
  refine S3_fi23 W_40_49 G_40_49 XZ_40_49 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_40_49 ++ (liftWord W_40_49).map zl) = XZ_40_49 ++ LWL_40_49 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_40_49 top1_40_49 top2_40_49 top3_40_49 top4_40_49 top5_40_49

end CFSG.LeanEval.Ore.Fi24S3
