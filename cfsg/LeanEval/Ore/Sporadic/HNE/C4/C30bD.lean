module

public import LeanEval.Ore.Sporadic.HNE.Cls3
public import LeanEval.Ore.Sporadic.HNE.E4Z

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

/-- class `30b` : word in `h1, h2` -/
@[expose] def w30b : List ℤ := [-1, -2, -1, -2, -1, 2, -1, -2, -2, -1, -2, -1, -2, -1, -2, -1, 2, 1, 2, 1, 2, 1, -2, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2]

/-- sifted path code of `ρ r` -/
@[expose] def cs30b : List PA := [(false, 0, 1117), (false, 1, 166), (false, 2, 0)]

@[expose] def A30b : ℕ → List ℕ := fun i => if i = 0 then [0,105,226,111,1170,131,306,956,466,1306,783,953,1013,627,1316,422,939,1258,558,948,734,1595,1391,1064,1683,1641,809,1403,1394,1807] else if i = 1 then [1] else [2]

theorem ok30b : ∀ l ∈ w30b, okLetter l := by
  unfold okLetter w30b; decide

end CFSG.LeanEval.Ore.HNE
