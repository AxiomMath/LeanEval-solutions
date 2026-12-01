module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_44_46
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_44_46
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_44_46
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_44_46
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_44_46
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_44_46

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_44_46 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_44_46) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_44_46) := by
  refine S3_fi23 W_44_46 G_44_46 XZ_44_46 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_44_46 ++ (liftWord W_44_46).map zl) = XZ_44_46 ++ LWL_44_46 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_44_46 top1_44_46 top2_44_46 top3_44_46 top4_44_46 top5_44_46

end CFSG.LeanEval.Ore.Fi24S3
