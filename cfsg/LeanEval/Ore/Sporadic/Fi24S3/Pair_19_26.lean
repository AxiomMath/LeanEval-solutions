module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_19_26
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_19_26
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_19_26
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_19_26
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_19_26
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_19_26

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_19_26 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_19_26) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_19_26) := by
  refine S3_fi23 W_19_26 G_19_26 XZ_19_26 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_19_26 ++ (liftWord W_19_26).map zl) = XZ_19_26 ++ LWL_19_26 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_19_26 top1_19_26 top2_19_26 top3_19_26 top4_19_26 top5_19_26

end CFSG.LeanEval.Ore.Fi24S3
