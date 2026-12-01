module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_76_83
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_76_83
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_76_83
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_76_83
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_76_83
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_76_83

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_76_83 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_76_83) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_76_83) := by
  refine S3_fi23 W_76_83 G_76_83 XZ_76_83 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_76_83 ++ (liftWord W_76_83).map zl) = XZ_76_83 ++ LWL_76_83 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_76_83 top1_76_83 top2_76_83 top3_76_83 top4_76_83 top5_76_83

end CFSG.LeanEval.Ore.Fi24S3
