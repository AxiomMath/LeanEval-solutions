module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_74_80
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_74_80
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_74_80
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_74_80
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_74_80
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_74_80

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_74_80 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_74_80) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_74_80) := by
  refine S3_fi23 W_74_80 G_74_80 XZ_74_80 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_74_80 ++ (liftWord W_74_80).map zl) = XZ_74_80 ++ LWL_74_80 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_74_80 top1_74_80 top2_74_80 top3_74_80 top4_74_80 top5_74_80

end CFSG.LeanEval.Ore.Fi24S3
