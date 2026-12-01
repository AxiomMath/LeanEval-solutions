module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_72_76
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_72_76
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_72_76
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_72_76
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_72_76
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_72_76

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_72_76 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_72_76) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_72_76) := by
  refine S3_fi23 W_72_76 G_72_76 XZ_72_76 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_72_76 ++ (liftWord W_72_76).map zl) = XZ_72_76 ++ LWL_72_76 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_72_76 top1_72_76 top2_72_76 top3_72_76 top4_72_76 top5_72_76

end CFSG.LeanEval.Ore.Fi24S3
