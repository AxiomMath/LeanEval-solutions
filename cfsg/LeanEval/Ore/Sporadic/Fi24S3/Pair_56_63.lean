module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_56_63
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_56_63
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_56_63
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_56_63
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_56_63
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_56_63

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_56_63 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_56_63) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_56_63) := by
  refine S3_fi23 W_56_63 G_56_63 XZ_56_63 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_56_63 ++ (liftWord W_56_63).map zl) = XZ_56_63 ++ LWL_56_63 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_56_63 top1_56_63 top2_56_63 top3_56_63 top4_56_63 top5_56_63

end CFSG.LeanEval.Ore.Fi24S3
