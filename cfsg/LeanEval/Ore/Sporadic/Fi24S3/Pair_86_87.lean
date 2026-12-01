module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_86_87
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_86_87
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_86_87
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_86_87
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_86_87
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_86_87

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_86_87 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_86_87) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_86_87) := by
  refine S3_fi23 W_86_87 G_86_87 XZ_86_87 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_86_87 ++ (liftWord W_86_87).map zl) = XZ_86_87 ++ LWL_86_87 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_86_87 top1_86_87 top2_86_87 top3_86_87 top4_86_87 top5_86_87

end CFSG.LeanEval.Ore.Fi24S3
