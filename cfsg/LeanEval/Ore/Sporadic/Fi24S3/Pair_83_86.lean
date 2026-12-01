module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge
public import LeanEval.Ore.Sporadic.Fi24S3.Pt0_83_86
public import LeanEval.Ore.Sporadic.Fi24S3.Pt1_83_86
public import LeanEval.Ore.Sporadic.Fi24S3.Pt2_83_86
public import LeanEval.Ore.Sporadic.Fi24S3.Pt3_83_86
public import LeanEval.Ore.Sporadic.Fi24S3.Pt4_83_86
public import LeanEval.Ore.Sporadic.Fi24S3.Pt5_83_86

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

theorem pair_83_86 : IsConj ((fi23EquivM.symm (CFSG.Sporadic.Fi23.wordJ W_83_86) : M) : J)
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.wordElt G_83_86) := by
  refine S3_fi23 W_83_86 G_83_86 XZ_83_86 (by decide +kernel) (by decide +kernel) ?_
  have e : (XZ_83_86 ++ (liftWord W_83_86).map zl) = XZ_83_86 ++ LWL_83_86 := rfl
  rw [e]
  exact eqB_of_six _ _ top0_83_86 top1_83_86 top2_83_86 top3_83_86 top4_83_86 top5_83_86

end CFSG.LeanEval.Ore.Fi24S3
