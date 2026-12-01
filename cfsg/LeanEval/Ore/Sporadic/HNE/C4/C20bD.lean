module

public import LeanEval.Ore.Sporadic.HNE.Cls3
public import LeanEval.Ore.Sporadic.HNE.E4Z

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

/-- class `20b` : word in `h1, h2` -/
@[expose] def w20b : List ℤ := [-1, 2, -1, -2, -1, 2, -1, -2, -2, -1, -2, -1, 2, -1, 2, -1, 2, -1, -2, -2, -1, -2, -1, 2, 1, 2, 1, 2, 1, -2, -2, -1, 2, -1, -2, -2, -1, -2, -2, -1, 2, -1, -2, -1]

/-- sifted path code of `ρ r` -/
@[expose] def cs20b : List PA := [(false, 0, 531), (false, 1, 181), (false, 2, 4)]

@[expose] def A20b : ℕ → List ℕ := fun i => if i = 0 then [0,16,148,311,159,611,172,173,308,133,306,605,169,1510,179,649,189,397,1172,769,1051,1704,821,509,564,986,370,1185,1686,1357,1822,1721,567,558,734,1311,1478,1898,1419,1914] else if i = 1 then [1,28] else [2]

theorem ok20b : ∀ l ∈ w20b, okLetter l := by
  unfold okLetter w20b; decide

end CFSG.LeanEval.Ore.HNE
