module

public import LeanEval.Ore.Sporadic.HNE.Cls3
public import LeanEval.Ore.Sporadic.HNE.E4Z

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

/-- class `10g` : word in `h1, h2` -/
@[expose] def w10g : List ℤ := [-2, -1, 2, -1, 2, -1, -2, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, -1, -2, -2, -1, -2, -1, -2, -2, -1, -2, -1, -2, -1, 2, -1]

/-- sifted path code of `ρ r` -/
@[expose] def cs10g : List PA := [(false, 0, 1360), (false, 1, 109), (false, 2, 8)]

@[expose] def A10g : ℕ → List ℕ := fun i => if i = 0 then [0,7,16,44,46,63,66,145,40,263,289,155,211,343,633,182,364,381,198,202,228,445,400,234,1170,246,123,308,636,514,306,593,1510,927,625,176,197,818,759,432,1271,1171,822,251,748,563,1486,977,832,1858,591,997,592,1487,973,1017,1019,1850,1120,1061,1074,807,616,878,1169,1621,1151,852,1585,1670,1319,1284,1031,1114,1444,876,923,678,1421,1063,949,1431,1459,1493,1839,1213,1445,1079,1062,752,1064,1298,830,1359,1312,1399,1914,1820,1065,1884] else if i = 1 then [1] else [2]

theorem ok10g : ∀ l ∈ w10g, okLetter l := by
  unfold okLetter w10g; decide

end CFSG.LeanEval.Ore.HNE
