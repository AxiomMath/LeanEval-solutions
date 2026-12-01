module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_25_29
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_25_29
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_25_29
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_25_29
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_25_29
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_25_29

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_25_29 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_25_29) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_25_29) := by
  refine S3_fi23 W_25_29 G_25_29 XZ_25_29 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_25_29 ++ (liftWord W_25_29).map zl) = XZ_25_29 ++ LWL_25_29 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_25_29 top1_25_29 top2_25_29 top3_25_29 top4_25_29 top5_25_29

end CFSG.LeanEval.Ore.Fi24S3
