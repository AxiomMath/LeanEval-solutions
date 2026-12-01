module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_44_51
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_44_51
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_44_51
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_44_51
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_44_51
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_44_51

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_44_51 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_44_51) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_44_51) := by
  refine S3_fi23 W_44_51 G_44_51 XZ_44_51 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_44_51 ++ (liftWord W_44_51).map zl) = XZ_44_51 ++ LWL_44_51 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_44_51 top1_44_51 top2_44_51 top3_44_51 top4_44_51 top5_44_51

end CFSG.LeanEval.Ore.Fi24S3
