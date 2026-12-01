module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_48_54
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_48_54
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_48_54
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_48_54
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_48_54
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_48_54

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_48_54 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_48_54) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_48_54) := by
  refine S3_fi23 W_48_54 G_48_54 XZ_48_54 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_48_54 ++ (liftWord W_48_54).map zl) = XZ_48_54 ++ LWL_48_54 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_48_54 top1_48_54 top2_48_54 top3_48_54 top4_48_54 top5_48_54

end CFSG.LeanEval.Ore.Fi24S3
