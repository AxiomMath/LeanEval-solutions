module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_39_47
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_39_47
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_39_47
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_39_47
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_39_47
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_39_47

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_39_47 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_39_47) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_39_47) := by
  refine S3_fi23 W_39_47 G_39_47 XZ_39_47 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_39_47 ++ (liftWord W_39_47).map zl) = XZ_39_47 ++ LWL_39_47 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_39_47 top1_39_47 top2_39_47 top3_39_47 top4_39_47 top5_39_47

end CFSG.LeanEval.Ore.Fi24S3
