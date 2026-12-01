module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_58_67
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_58_67
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_58_67
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_58_67
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_58_67
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_58_67

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_58_67 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_58_67) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_58_67) := by
  refine S3_fi23 W_58_67 G_58_67 XZ_58_67 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_58_67 ++ (liftWord W_58_67).map zl) = XZ_58_67 ++ LWL_58_67 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_58_67 top1_58_67 top2_58_67 top3_58_67 top4_58_67 top5_58_67

end CFSG.LeanEval.Ore.Fi24S3
