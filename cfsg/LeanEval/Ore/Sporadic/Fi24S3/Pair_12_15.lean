module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_12_15
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_12_15
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_12_15
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_12_15
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_12_15
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_12_15

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_12_15 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_12_15) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_12_15) := by
  refine S3_fi23 W_12_15 G_12_15 XZ_12_15 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_12_15 ++ (liftWord W_12_15).map zl) = XZ_12_15 ++ LWL_12_15 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_12_15 top1_12_15 top2_12_15 top3_12_15 top4_12_15 top5_12_15

end CFSG.LeanEval.Ore.Fi24S3
