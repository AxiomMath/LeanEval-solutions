module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_53_60
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_53_60
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_53_60
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_53_60
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_53_60
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_53_60

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_53_60 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_53_60) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_53_60) := by
  refine S3_fi23 W_53_60 G_53_60 XZ_53_60 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_53_60 ++ (liftWord W_53_60).map zl) = XZ_53_60 ++ LWL_53_60 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_53_60 top1_53_60 top2_53_60 top3_53_60 top4_53_60 top5_53_60

end CFSG.LeanEval.Ore.Fi24S3
