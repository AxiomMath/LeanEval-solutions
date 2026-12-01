module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_82_85
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_82_85
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_82_85
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_82_85
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_82_85
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_82_85

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_82_85 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_82_85) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_82_85) := by
  refine S3_fi23 W_82_85 G_82_85 XZ_82_85 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_82_85 ++ (liftWord W_82_85).map zl) = XZ_82_85 ++ LWL_82_85 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_82_85 top1_82_85 top2_82_85 top3_82_85 top4_82_85 top5_82_85

end CFSG.LeanEval.Ore.Fi24S3
