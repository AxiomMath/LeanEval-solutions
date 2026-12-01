module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_49_55
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_49_55
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_49_55
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_49_55
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_49_55
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_49_55

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_49_55 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_49_55) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_49_55) := by
  refine S3_fi23 W_49_55 G_49_55 XZ_49_55 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_49_55 ++ (liftWord W_49_55).map zl) = XZ_49_55 ++ LWL_49_55 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_49_55 top1_49_55 top2_49_55 top3_49_55 top4_49_55 top5_49_55

end CFSG.LeanEval.Ore.Fi24S3
