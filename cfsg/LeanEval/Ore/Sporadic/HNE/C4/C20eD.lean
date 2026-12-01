module

public import LeanEval.Ore.Sporadic.HNE.Cls3
public import LeanEval.Ore.Sporadic.HNE.E4Z

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

/-- class `20e` : word in `h1, h2` -/
@[expose] def w20e : List ℤ := [-1, 2, -1, -2, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 2, -1, -2, -2, -2, -1, 2, -1, 2, -1, -2, -1, 2, -1, -2, -2, -1]

/-- sifted path code of `ρ r` -/
@[expose] def cs20e : List PA := [(false, 0, 993), (false, 1, 121), (false, 2, 2)]

@[expose] def A20e : ℕ → List ℕ := fun i => if i = 0 then [0,38,145,123,152,306,1442,1374,1016,1033,1085,1591,1656,768,1259,615,1472,1879,1744,1734] else if i = 1 then [1] else [2]

theorem ok20e : ∀ l ∈ w20e, okLetter l := by
  unfold okLetter w20e; decide

end CFSG.LeanEval.Ore.HNE
