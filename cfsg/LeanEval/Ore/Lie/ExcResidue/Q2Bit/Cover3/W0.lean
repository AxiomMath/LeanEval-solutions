module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.Cover3.Base

public section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Cover3

open CFSG.LeanEval.Ore.ExcResidue

@[expose] def W0 : List (List Nat × Wit) := [
  ([49, 49, 49], ⟨[1, 4, 6], [1, 6, 2], [3, 7, 1], [4, 5, 3], false⟩),
  ([49, 50], ⟨[1, 7, 3], [1, 5, 6], [5, 6, 2], [7, 4, 6], true⟩),
  ([49, 113], ⟨[3, 7, 2], [5, 4, 3], [1, 7, 4], [1, 7, 4], false⟩),
  ([51], ⟨[6, 7, 5], [3, 6, 7], [7, 6, 3], [3, 7, 5], false⟩),
  ([177], ⟨[7, 5, 4], [6, 3, 4], [5, 2, 1], [4, 2, 5], false⟩),
  ([209], ⟨[6, 4, 1], [4, 3, 2], [2, 6, 5], [7, 1, 3], true⟩)
]

set_option maxRecDepth 1000000 in
theorem ok0 : chunkOK 3 S Si W0 = true := by decide +kernel

end CFSG.LeanEval.Ore.ExcResidue.Q2Cover3
