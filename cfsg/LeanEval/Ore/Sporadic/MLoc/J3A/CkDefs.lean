module

public import LeanEval.Ore.Sporadic.MLoc.J3A.Chunk

/-!
# J3A: the chunk data of the chain program
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.J3A

open CFSG.KD.BrFi24

/-- the `j`-th word of the chain program -/
@[expose] def chainW (j : ℕ) : List ℤ := (CFSG.Sporadic.Fi24.Native.chainWords ())[j]!

/-- number of blocks of 24 letters -/
@[expose] def nch (j : ℕ) : ℕ := ((chainW j).length + 23) / 24

/-- the codes of the partial products: `RS j 0 = L (2j)`, `RS j i` (`0 < i < nch j`) from the data, `RS j (nch j) = 1` -/
@[expose] noncomputable def RS (j i : ℕ) : ℕ :=
  if i = 0 then LC (2 * j) else if nch j ≤ i then ONE else limbs ((RSL.getD j []).getD (i - 1) [])

end CFSG.LeanEval.Ore.J3A
