module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_20_25
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_20_25
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_20_25
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_20_25
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_20_25
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_20_25

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_20_25 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_20_25) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_20_25) := by
  refine S3_fi23 W_20_25 G_20_25 XZ_20_25 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_20_25 ++ (liftWord W_20_25).map zl) = XZ_20_25 ++ LWL_20_25 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_20_25 top1_20_25 top2_20_25 top3_20_25 top4_20_25 top5_20_25

end CFSG.LeanEval.Ore.Fi24S3
