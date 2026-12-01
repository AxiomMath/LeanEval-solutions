module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_75_81
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_75_81
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_75_81
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_75_81
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_75_81
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_75_81

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_75_81 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_75_81) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_75_81) := by
  refine S3_fi23 W_75_81 G_75_81 XZ_75_81 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_75_81 ++ (liftWord W_75_81).map zl) = XZ_75_81 ++ LWL_75_81 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_75_81 top1_75_81 top2_75_81 top3_75_81 top4_75_81 top5_75_81

end CFSG.LeanEval.Ore.Fi24S3
