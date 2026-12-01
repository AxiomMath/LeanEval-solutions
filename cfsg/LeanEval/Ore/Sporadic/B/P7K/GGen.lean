module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocalElems

/-!
# P7K: the generators of the complement `K` of `⟨xSeven⟩` in `C_B(xSeven)`
-/

public section

namespace CFSG.LeanEval.Ore.P7K

open CFSG.Monster.B CFSG.Blueprint
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal

/-- The five generators of a complement `K ≅ 2.L3(4).2` of `⟨xSeven⟩` in `C_B(xSeven)`:
`sThree, sFour, fSeven, uOne, uTwo` (words in the corpus generators `ySeven, tauOne, tauTwo, eSeven`);
they commute with `xSeven` (`LocalParts`). -/
@[expose] noncomputable def gGen : Fin 5 → NativeSporadic.B := ![sThree, sFour, fSeven, uOne, uTwo]

end CFSG.LeanEval.Ore.P7K
