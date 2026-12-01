module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_35_39
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_35_39
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_35_39
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_35_39
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_35_39
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_35_39

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_35_39 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_35_39) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_35_39) := by
  refine S3_fi23 W_35_39 G_35_39 XZ_35_39 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_35_39 ++ (liftWord W_35_39).map zl) = XZ_35_39 ++ LWL_35_39 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_35_39 top1_35_39 top2_35_39 top3_35_39 top4_35_39 top5_35_39

end CFSG.LeanEval.Ore.Fi24S3
