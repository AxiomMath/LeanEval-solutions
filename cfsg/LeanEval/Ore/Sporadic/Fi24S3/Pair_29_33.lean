module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_29_33
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_29_33
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_29_33
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_29_33
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_29_33
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_29_33

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_29_33 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_29_33) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_29_33) := by
  refine S3_fi23 W_29_33 G_29_33 XZ_29_33 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_29_33 ++ (liftWord W_29_33).map zl) = XZ_29_33 ++ LWL_29_33 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_29_33 top1_29_33 top2_29_33 top3_29_33 top4_29_33 top5_29_33

end CFSG.LeanEval.Ore.Fi24S3
