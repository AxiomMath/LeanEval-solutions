module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_51_58
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_51_58
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_51_58
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_51_58
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_51_58
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_51_58

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_51_58 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_51_58) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_51_58) := by
  refine S3_fi23 W_51_58 G_51_58 XZ_51_58 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_51_58 ++ (liftWord W_51_58).map zl) = XZ_51_58 ++ LWL_51_58 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_51_58 top1_51_58 top2_51_58 top3_51_58 top4_51_58 top5_51_58

end CFSG.LeanEval.Ore.Fi24S3
