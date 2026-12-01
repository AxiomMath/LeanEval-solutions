module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_16_20
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_16_20
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_16_20
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_16_20
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_16_20
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_16_20

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_16_20 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_16_20) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_16_20) := by
  refine S3_fi23 W_16_20 G_16_20 XZ_16_20 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_16_20 ++ (liftWord W_16_20).map zl) = XZ_16_20 ++ LWL_16_20 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_16_20 top1_16_20 top2_16_20 top3_16_20 top4_16_20 top5_16_20

end CFSG.LeanEval.Ore.Fi24S3
