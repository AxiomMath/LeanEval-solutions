module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_102_96
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_102_96
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_102_96
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_102_96
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_102_96
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_102_96

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_102_96 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_102_96) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_102_96) := by
  refine S3_fi23 W_102_96 G_102_96 XZ_102_96 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_102_96 ++ (liftWord W_102_96).map zl) = XZ_102_96 ++ LWL_102_96 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_102_96 top1_102_96 top2_102_96 top3_102_96 top4_102_96 top5_102_96

end CFSG.LeanEval.Ore.Fi24S3
