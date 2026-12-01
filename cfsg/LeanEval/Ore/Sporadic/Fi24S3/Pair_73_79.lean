module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_73_79
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_73_79
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_73_79
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_73_79
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_73_79
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_73_79

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_73_79 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_73_79) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_73_79) := by
  refine S3_fi23 W_73_79 G_73_79 XZ_73_79 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_73_79 ++ (liftWord W_73_79).map zl) = XZ_73_79 ++ LWL_73_79 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_73_79 top1_73_79 top2_73_79 top3_73_79 top4_73_79 top5_73_79

end CFSG.LeanEval.Ore.Fi24S3
