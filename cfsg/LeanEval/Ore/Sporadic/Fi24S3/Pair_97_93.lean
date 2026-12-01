module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_97_93
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_97_93
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_97_93
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_97_93
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_97_93
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_97_93

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_97_93 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_97_93) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_97_93) := by
  refine S3_fi23 W_97_93 G_97_93 XZ_97_93 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_97_93 ++ (liftWord W_97_93).map zl) = XZ_97_93 ++ LWL_97_93 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_97_93 top1_97_93 top2_97_93 top3_97_93 top4_97_93 top5_97_93

end CFSG.LeanEval.Ore.Fi24S3
