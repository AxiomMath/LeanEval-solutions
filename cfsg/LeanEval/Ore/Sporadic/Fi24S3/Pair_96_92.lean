module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_96_92
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_96_92
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_96_92
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_96_92
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_96_92
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_96_92

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_96_92 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_96_92) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_96_92) := by
  refine S3_fi23 W_96_92 G_96_92 XZ_96_92 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_96_92 ++ (liftWord W_96_92).map zl) = XZ_96_92 ++ LWL_96_92 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_96_92 top1_96_92 top2_96_92 top3_96_92 top4_96_92 top5_96_92

end CFSG.LeanEval.Ore.Fi24S3
