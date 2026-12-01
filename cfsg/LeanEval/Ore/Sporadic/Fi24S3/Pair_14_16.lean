module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_14_16
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_14_16
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_14_16
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_14_16
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_14_16
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_14_16

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_14_16 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_14_16) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_14_16) := by
  refine S3_fi23 W_14_16 G_14_16 XZ_14_16 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_14_16 ++ (liftWord W_14_16).map zl) = XZ_14_16 ++ LWL_14_16 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_14_16 top1_14_16 top2_14_16 top3_14_16 top4_14_16 top5_14_16

end CFSG.LeanEval.Ore.Fi24S3
