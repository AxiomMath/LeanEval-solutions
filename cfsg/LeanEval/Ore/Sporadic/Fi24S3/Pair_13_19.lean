module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_13_19
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_13_19
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_13_19
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_13_19
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_13_19
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_13_19

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_13_19 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_13_19) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_13_19) := by
  refine S3_fi23 W_13_19 G_13_19 XZ_13_19 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_13_19 ++ (liftWord W_13_19).map zl) = XZ_13_19 ++ LWL_13_19 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_13_19 top1_13_19 top2_13_19 top3_13_19 top4_13_19 top5_13_19

end CFSG.LeanEval.Ore.Fi24S3
