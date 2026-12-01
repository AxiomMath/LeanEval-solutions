module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_32_35
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_32_35
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_32_35
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_32_35
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_32_35
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_32_35

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_32_35 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_32_35) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_32_35) := by
  refine S3_fi23 W_32_35 G_32_35 XZ_32_35 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_32_35 ++ (liftWord W_32_35).map zl) = XZ_32_35 ++ LWL_32_35 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_32_35 top1_32_35 top2_32_35 top3_32_35 top4_32_35 top5_32_35

end CFSG.LeanEval.Ore.Fi24S3
