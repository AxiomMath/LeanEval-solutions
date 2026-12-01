module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_68_75
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_68_75
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_68_75
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_68_75
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_68_75
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_68_75

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_68_75 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_68_75) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_68_75) := by
  refine S3_fi23 W_68_75 G_68_75 XZ_68_75 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_68_75 ++ (liftWord W_68_75).map zl) = XZ_68_75 ++ LWL_68_75 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_68_75 top1_68_75 top2_68_75 top3_68_75 top4_68_75 top5_68_75

end CFSG.LeanEval.Ore.Fi24S3
