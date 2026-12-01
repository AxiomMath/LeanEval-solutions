module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_36_40
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_36_40
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_36_40
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_36_40
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_36_40
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_36_40

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_36_40 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_36_40) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_36_40) := by
  refine S3_fi23 W_36_40 G_36_40 XZ_36_40 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_36_40 ++ (liftWord W_36_40).map zl) = XZ_36_40 ++ LWL_36_40 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_36_40 top1_36_40 top2_36_40 top3_36_40 top4_36_40 top5_36_40

end CFSG.LeanEval.Ore.Fi24S3
