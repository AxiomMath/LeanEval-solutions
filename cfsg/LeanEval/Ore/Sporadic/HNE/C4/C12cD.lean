module

public import LeanEval.Ore.Sporadic.HNE.Cls3
public import LeanEval.Ore.Sporadic.HNE.E4Z

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

/-- class `12c` : word in `h1, h2` -/
@[expose] def w12c : List ℤ := [2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, -1, -2, -1, 2, -1, 2, -1, -2, -1, -2, -1, -2, -1, -2, -1, 2, -1, 2, -1, -2, -2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -2, -1, -2, -2]

/-- sifted path code of `ρ r` -/
@[expose] def cs12c : List PA := [(false, 0, 286), (false, 1, 27), (false, 2, 7)]

@[expose] def A12c : ℕ → List ℕ := fun i => if i = 0 then [0,396,800,306,563,832,1204,1671,696,1542,1158,1661] else if i = 1 then [1] else [2]

theorem ok12c : ∀ l ∈ w12c, okLetter l := by
  unfold okLetter w12c; decide

end CFSG.LeanEval.Ore.HNE
