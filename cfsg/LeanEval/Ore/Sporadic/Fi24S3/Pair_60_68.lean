module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_60_68
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_60_68
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_60_68
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_60_68
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_60_68
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_60_68

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_60_68 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_60_68) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_60_68) := by
  refine S3_fi23 W_60_68 G_60_68 XZ_60_68 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_60_68 ++ (liftWord W_60_68).map zl) = XZ_60_68 ++ LWL_60_68 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_60_68 top1_60_68 top2_60_68 top3_60_68 top4_60_68 top5_60_68

end CFSG.LeanEval.Ore.Fi24S3
