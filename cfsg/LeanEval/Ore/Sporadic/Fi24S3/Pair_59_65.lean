module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_59_65
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_59_65
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_59_65
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_59_65
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_59_65
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_59_65

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_59_65 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_59_65) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_59_65) := by
  refine S3_fi23 W_59_65 G_59_65 XZ_59_65 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_59_65 ++ (liftWord W_59_65).map zl) = XZ_59_65 ++ LWL_59_65 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_59_65 top1_59_65 top2_59_65 top3_59_65 top4_59_65 top5_59_65

end CFSG.LeanEval.Ore.Fi24S3
