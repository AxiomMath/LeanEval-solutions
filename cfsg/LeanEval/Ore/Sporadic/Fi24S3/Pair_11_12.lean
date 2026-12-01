module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_11_12
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_11_12
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_11_12
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_11_12
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_11_12
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_11_12

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_11_12 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_11_12) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_11_12) := by
  refine S3_fi23 W_11_12 G_11_12 XZ_11_12 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_11_12 ++ (liftWord W_11_12).map zl) = XZ_11_12 ++ LWL_11_12 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_11_12 top1_11_12 top2_11_12 top3_11_12 top4_11_12 top5_11_12

end CFSG.LeanEval.Ore.Fi24S3
