module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_15_21
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_15_21
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_15_21
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_15_21
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_15_21
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_15_21

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_15_21 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_15_21) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_15_21) := by
  refine S3_fi23 W_15_21 G_15_21 XZ_15_21 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_15_21 ++ (liftWord W_15_21).map zl) = XZ_15_21 ++ LWL_15_21 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_15_21 top1_15_21 top2_15_21 top3_15_21 top4_15_21 top5_15_21

end CFSG.LeanEval.Ore.Fi24S3
