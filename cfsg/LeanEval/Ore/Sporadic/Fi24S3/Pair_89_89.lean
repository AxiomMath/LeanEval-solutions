module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_89_89
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_89_89
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_89_89
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_89_89
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_89_89
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_89_89

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_89_89 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_89_89) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_89_89) := by
  refine S3_fi23 W_89_89 G_89_89 XZ_89_89 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_89_89 ++ (liftWord W_89_89).map zl) = XZ_89_89 ++ LWL_89_89 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_89_89 top1_89_89 top2_89_89 top3_89_89 top4_89_89 top5_89_89

end CFSG.LeanEval.Ore.Fi24S3
