module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyCode

/-!
# Hy certificate: codes of the generators `h0, h1, h2` of `H` and their inverses
-/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3 (Wc mm cMat cId)

theorem hCodes_ok : ∀ l < 6, Wc (if l < 3 then hWd l else invW (hWd (l - 3))) = cHL.getD l 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.M
