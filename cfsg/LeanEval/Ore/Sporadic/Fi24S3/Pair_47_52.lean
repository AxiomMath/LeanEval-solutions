module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_47_52
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_47_52
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_47_52
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_47_52
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_47_52
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_47_52

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_47_52 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_47_52) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_47_52) := by
  refine S3_fi23 W_47_52 G_47_52 XZ_47_52 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_47_52 ++ (liftWord W_47_52).map zl) = XZ_47_52 ++ LWL_47_52 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_47_52 top1_47_52 top2_47_52 top3_47_52 top4_47_52 top5_47_52

end CFSG.LeanEval.Ore.Fi24S3
