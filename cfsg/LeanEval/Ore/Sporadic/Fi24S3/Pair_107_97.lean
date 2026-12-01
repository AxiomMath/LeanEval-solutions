module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_107_97
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_107_97
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_107_97
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_107_97
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_107_97
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_107_97

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_107_97 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_107_97) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_107_97) := by
  refine S3_fi23 W_107_97 G_107_97 XZ_107_97 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_107_97 ++ (liftWord W_107_97).map zl) = XZ_107_97 ++ LWL_107_97 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_107_97 top1_107_97 top2_107_97 top3_107_97 top4_107_97 top5_107_97

end CFSG.LeanEval.Ore.Fi24S3
