module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_28_32
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_28_32
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_28_32
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_28_32
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_28_32
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_28_32

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_28_32 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_28_32) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_28_32) := by
  refine S3_fi23 W_28_32 G_28_32 XZ_28_32 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_28_32 ++ (liftWord W_28_32).map zl) = XZ_28_32 ++ LWL_28_32 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_28_32 top1_28_32 top2_28_32 top3_28_32 top4_28_32 top5_28_32

end CFSG.LeanEval.Ore.Fi24S3
