module

public import LeanEval.Ore.Sporadic.HNE.Cls3
public import LeanEval.Ore.Sporadic.HNE.E4Z

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

/-- class `20d` : word in `h1, h2` -/
@[expose] def w20d : List ℤ := [-1, 2, -1, -2, -2, -1, -2, -1, -2, -1, -2, -2, -1, -2, -2, -1, -2, -1, 2, -1, -2, -2, -1, -2, -2, -1, -2, -2, -1, -1, 2, -1, 2, -1, -2, -1, 2, -1, -2, -2]

/-- sifted path code of `ρ r` -/
@[expose] def cs20d : List PA := [(false, 0, 942), (false, 1, 91), (false, 2, 6)]

@[expose] def A20d : ℕ → List ℕ := fun i => if i = 0 then [0,104,225,899,295,306,582,352,608,715,1083,1602,1736,999,1702,1801,1750,1719,1838,1451] else if i = 1 then [1] else [2]

theorem ok20d : ∀ l ∈ w20d, okLetter l := by
  unfold okLetter w20d; decide

end CFSG.LeanEval.Ore.HNE
