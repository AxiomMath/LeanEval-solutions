module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_63_72
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_63_72
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_63_72
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_63_72
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_63_72
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_63_72

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_63_72 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_63_72) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_63_72) := by
  refine S3_fi23 W_63_72 G_63_72 XZ_63_72 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_63_72 ++ (liftWord W_63_72).map zl) = XZ_63_72 ++ LWL_63_72 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_63_72 top1_63_72 top2_63_72 top3_63_72 top4_63_72 top5_63_72

end CFSG.LeanEval.Ore.Fi24S3
