module

public import LeanEval.Ore.Sporadic.HNE.Cls3
public import LeanEval.Ore.Sporadic.HNE.E4Z

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

/-- class `20a` : word in `h1, h2` -/
@[expose] def w20a : List ℤ := [1, 2, 2, 1, 2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, -1, -2, -1, 2, -1, 2, -1, -2, -1, -2, 1, 2, 1, 2, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, 2]

/-- sifted path code of `ρ r` -/
@[expose] def cs20a : List PA := [(false, 0, 168), (false, 1, 164), (false, 2, 5)]

@[expose] def A20a : ℕ → List ℕ := fun i => if i = 0 then [0,56,366,399,128,148,311,159,211,173,181,219,133,306,649,189,432,793,1704,819,838,509,1724,1850,1058,1086,370,1686,1822,1607,836,873,1384,909,567,1373,1854,1419,1748,1884] else if i = 1 then [1,28] else [2]

theorem ok20a : ∀ l ∈ w20a, okLetter l := by
  unfold okLetter w20a; decide

end CFSG.LeanEval.Ore.HNE
