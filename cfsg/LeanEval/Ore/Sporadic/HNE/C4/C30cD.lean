module

public import LeanEval.Ore.Sporadic.HNE.Cls3
public import LeanEval.Ore.Sporadic.HNE.E4Z

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

/-- class `30c` : word in `h1, h2` -/
@[expose] def w30c : List ℤ := [2, -1, -2, -1, 2, -1, -2, -1, -2, -1, 2, -1, -2, -1, -2, -1, 2, -1, -2, -1, -2, -1, 2, -1, 2, 1, -2, 1, 2, 1, 2, 2, -1, -2, -1, 2, -1, 2, -1, -2, -2, -1, -2, -1]

/-- sifted path code of `ρ r` -/
@[expose] def cs30c : List PA := [(false, 0, 756), (false, 1, 26), (false, 2, 5)]

@[expose] def A30c : ℕ → List ℕ := fun i => if i = 0 then [0,629,149,306,312,322,1412,827,628,926,563,832,591,997,826,829,1698,893,1901,1673,1491,1808,1116,1256,965,1439,908,1794,1313,1865] else if i = 1 then [1] else [2]

theorem ok30c : ∀ l ∈ w30c, okLetter l := by
  unfold okLetter w30c; decide

end CFSG.LeanEval.Ore.HNE
