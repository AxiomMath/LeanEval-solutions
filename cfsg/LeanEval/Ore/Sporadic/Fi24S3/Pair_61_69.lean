module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_61_69
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_61_69
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_61_69
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_61_69
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_61_69
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_61_69

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_61_69 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_61_69) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_61_69) := by
  refine S3_fi23 W_61_69 G_61_69 XZ_61_69 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_61_69 ++ (liftWord W_61_69).map zl) = XZ_61_69 ++ LWL_61_69 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_61_69 top1_61_69 top2_61_69 top3_61_69 top4_61_69 top5_61_69

end CFSG.LeanEval.Ore.Fi24S3
