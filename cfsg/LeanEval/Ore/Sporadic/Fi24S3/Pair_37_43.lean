module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_37_43
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_37_43
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_37_43
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_37_43
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_37_43
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_37_43

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_37_43 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_37_43) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_37_43) := by
  refine S3_fi23 W_37_43 G_37_43 XZ_37_43 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_37_43 ++ (liftWord W_37_43).map zl) = XZ_37_43 ++ LWL_37_43 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_37_43 top1_37_43 top2_37_43 top3_37_43 top4_37_43 top5_37_43

end CFSG.LeanEval.Ore.Fi24S3
