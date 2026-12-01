module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_93_91
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_93_91
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_93_91
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_93_91
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_93_91
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_93_91

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_93_91 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_93_91) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_93_91) := by
  refine S3_fi23 W_93_91 G_93_91 XZ_93_91 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_93_91 ++ (liftWord W_93_91).map zl) = XZ_93_91 ++ LWL_93_91 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_93_91 top1_93_91 top2_93_91 top3_93_91 top4_93_91 top5_93_91

end CFSG.LeanEval.Ore.Fi24S3
