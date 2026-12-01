module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_72_77
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_72_77
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_72_77
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_72_77
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_72_77
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_72_77

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_72_77 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_72_77) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_72_77) := by
  refine S3_fi23 W_72_77 G_72_77 XZ_72_77 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_72_77 ++ (liftWord W_72_77).map zl) = XZ_72_77 ++ LWL_72_77 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_72_77 top1_72_77 top2_72_77 top3_72_77 top4_72_77 top5_72_77

end CFSG.LeanEval.Ore.Fi24S3
