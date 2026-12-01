module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_20_24
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_20_24
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_20_24
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_20_24
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_20_24
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_20_24

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_20_24 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_20_24) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_20_24) := by
  refine S3_fi23 W_20_24 G_20_24 XZ_20_24 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_20_24 ++ (liftWord W_20_24).map zl) = XZ_20_24 ++ LWL_20_24 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_20_24 top1_20_24 top2_20_24 top3_20_24 top4_20_24 top5_20_24

end CFSG.LeanEval.Ore.Fi24S3
