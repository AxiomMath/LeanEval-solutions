module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_62_71
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_62_71
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_62_71
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_62_71
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_62_71
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_62_71

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_62_71 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_62_71) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_62_71) := by
  refine S3_fi23 W_62_71 G_62_71 XZ_62_71 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_62_71 ++ (liftWord W_62_71).map zl) = XZ_62_71 ++ LWL_62_71 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_62_71 top1_62_71 top2_62_71 top3_62_71 top4_62_71 top5_62_71

end CFSG.LeanEval.Ore.Fi24S3
