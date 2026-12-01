module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_99_95
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_99_95
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_99_95
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_99_95
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_99_95
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_99_95

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_99_95 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_99_95) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_99_95) := by
  refine S3_fi23 W_99_95 G_99_95 XZ_99_95 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_99_95 ++ (liftWord W_99_95).map zl) = XZ_99_95 ++ LWL_99_95 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_99_95 top1_99_95 top2_99_95 top3_99_95 top4_99_95 top5_99_95

end CFSG.LeanEval.Ore.Fi24S3
