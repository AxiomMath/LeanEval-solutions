module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_55_61
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_55_61
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_55_61
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_55_61
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_55_61
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_55_61

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_55_61 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_55_61) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_55_61) := by
  refine S3_fi23 W_55_61 G_55_61 XZ_55_61 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_55_61 ++ (liftWord W_55_61).map zl) = XZ_55_61 ++ LWL_55_61 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_55_61 top1_55_61 top2_55_61 top3_55_61 top4_55_61 top5_55_61

end CFSG.LeanEval.Ore.Fi24S3
