module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_98_94
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_98_94
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_98_94
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_98_94
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_98_94
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_98_94

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_98_94 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_98_94) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_98_94) := by
  refine S3_fi23 W_98_94 G_98_94 XZ_98_94 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_98_94 ++ (liftWord W_98_94).map zl) = XZ_98_94 ++ LWL_98_94 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_98_94 top1_98_94 top2_98_94 top3_98_94 top4_98_94 top5_98_94

end CFSG.LeanEval.Ore.Fi24S3
