module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_50_57
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_50_57
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_50_57
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_50_57
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_50_57
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_50_57

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_50_57 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_50_57) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_50_57) := by
  refine S3_fi23 W_50_57 G_50_57 XZ_50_57 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_50_57 ++ (liftWord W_50_57).map zl) = XZ_50_57 ++ LWL_50_57 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_50_57 top1_50_57 top2_50_57 top3_50_57 top4_50_57 top5_50_57

end CFSG.LeanEval.Ore.Fi24S3
