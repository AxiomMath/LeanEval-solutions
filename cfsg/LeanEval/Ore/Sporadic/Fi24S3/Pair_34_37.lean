module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_34_37
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_34_37
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_34_37
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_34_37
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_34_37
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_34_37

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_34_37 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_34_37) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_34_37) := by
  refine S3_fi23 W_34_37 G_34_37 XZ_34_37 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_34_37 ++ (liftWord W_34_37).map zl) = XZ_34_37 ++ LWL_34_37 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_34_37 top1_34_37 top2_34_37 top3_34_37 top4_34_37 top5_34_37

end CFSG.LeanEval.Ore.Fi24S3
