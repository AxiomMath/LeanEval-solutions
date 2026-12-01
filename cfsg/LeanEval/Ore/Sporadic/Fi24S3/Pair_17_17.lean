module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_17_17
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_17_17
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_17_17
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_17_17
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_17_17
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_17_17

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_17_17 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_17_17) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_17_17) := by
  refine S3_fi23 W_17_17 G_17_17 XZ_17_17 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_17_17 ++ (liftWord W_17_17).map zl) = XZ_17_17 ++ LWL_17_17 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_17_17 top1_17_17 top2_17_17 top3_17_17 top4_17_17 top5_17_17

end CFSG.LeanEval.Ore.Fi24S3
