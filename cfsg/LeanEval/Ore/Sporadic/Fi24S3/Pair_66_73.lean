module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_66_73
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_66_73
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_66_73
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_66_73
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_66_73
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_66_73

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_66_73 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_66_73) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_66_73) := by
  refine S3_fi23 W_66_73 G_66_73 XZ_66_73 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_66_73 ++ (liftWord W_66_73).map zl) = XZ_66_73 ++ LWL_66_73 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_66_73 top1_66_73 top2_66_73 top3_66_73 top4_66_73 top5_66_73

end CFSG.LeanEval.Ore.Fi24S3
