module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_56_62
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_56_62
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_56_62
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_56_62
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_56_62
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_56_62

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_56_62 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_56_62) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_56_62) := by
  refine S3_fi23 W_56_62 G_56_62 XZ_56_62 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_56_62 ++ (liftWord W_56_62).map zl) = XZ_56_62 ++ LWL_56_62 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_56_62 top1_56_62 top2_56_62 top3_56_62 top4_56_62 top5_56_62

end CFSG.LeanEval.Ore.Fi24S3
