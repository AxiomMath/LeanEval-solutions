module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_57_64
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_57_64
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_57_64
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_57_64
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_57_64
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_57_64

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_57_64 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_57_64) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_57_64) := by
  refine S3_fi23 W_57_64 G_57_64 XZ_57_64 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_57_64 ++ (liftWord W_57_64).map zl) = XZ_57_64 ++ LWL_57_64 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_57_64 top1_57_64 top2_57_64 top3_57_64 top4_57_64 top5_57_64

end CFSG.LeanEval.Ore.Fi24S3
