module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_41_48
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_41_48
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_41_48
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_41_48
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_41_48
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_41_48

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_41_48 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_41_48) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_41_48) := by
  refine S3_fi23 W_41_48 G_41_48 XZ_41_48 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_41_48 ++ (liftWord W_41_48).map zl) = XZ_41_48 ++ LWL_41_48 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_41_48 top1_41_48 top2_41_48 top3_41_48 top4_41_48 top5_41_48

end CFSG.LeanEval.Ore.Fi24S3
