module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_43_44
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_43_44
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_43_44
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_43_44
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_43_44
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_43_44

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_43_44 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_43_44) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_43_44) := by
  refine S3_fi23 W_43_44 G_43_44 XZ_43_44 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_43_44 ++ (liftWord W_43_44).map zl) = XZ_43_44 ++ LWL_43_44 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_43_44 top1_43_44 top2_43_44 top3_43_44 top4_43_44 top5_43_44

end CFSG.LeanEval.Ore.Fi24S3
