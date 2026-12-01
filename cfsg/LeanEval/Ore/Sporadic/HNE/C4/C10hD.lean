module

public import LeanEval.Ore.Sporadic.HNE.Cls3
public import LeanEval.Ore.Sporadic.HNE.E4Z

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.HNSchreier
  CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.Sporadic.LySchreier CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN

/-- class `10h` : word in `h1, h2` -/
@[expose] def w10h : List ℤ := [2, 1, 2, 1, -2, 1, -2, 1, 2, 2, -1, -2, -1, -2, -1, -2, -1, 2, -1, 2, -1, -2, -1, -2, -1, 2, 1, 2, 2, 1, -2, 1]

/-- sifted path code of `ρ r` -/
@[expose] def cs10h : List PA := [(false, 0, 487), (false, 1, 185), (false, 2, 8)]

@[expose] def A10h : ℕ → List ℕ := fun i => if i = 0 then [0,18,11,81,46,26,111,138,75,159,83,172,633,180,398,104,225,472,473,518,304,306,317,593,325,605,1023,169,921,675,1134,961,818,1172,210,759,431,769,483,1051,463,1052,249,537,929,619,1440,1200,991,732,1479,598,1454,1017,1470,1505,622,1049,1061,673,1132,692,703,616,736,422,895,1319,1684,901,936,1458,1705,811,1721,1727,854,884,932,567,1421,945,1431,1186,1182,1477,1039,1445,1311,1174,704,1409,1631,1195,1791,1449,967,1773,1678,1918] else if i = 1 then [1] else [2]

theorem ok10h : ∀ l ∈ w10h, okLetter l := by
  unfold okLetter w10h; decide

end CFSG.LeanEval.Ore.HNE
