module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyCode

/-!
# Hy certificate: the stabilizer `S` of `v0` (1296 elements)
-/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3 (Wc mm cMat cId)

theorem stW_letters : ∀ w ∈ stW, ∀ l ∈ w, l < 6 := by decide +kernel

theorem stW_fix : ∀ w ∈ stW, mm (Hc w) cV0 = cV0 := by decide +kernel

theorem stree_ok : sList.length = 1296 ∧ sList.getD 0 0 = cId ∧
    (∀ n < 1296, 0 < n → sPar.getD n 0 < n ∧ sLab.getD n 0 < stW.length ∧
      sList.getD n 0 = mm (sList.getD (sPar.getD n 0) 0) (Hc (stW.getD (sLab.getD n 0) []))) ∧
    sList.Nodup := by
  decide +kernel

end CFSG.LeanEval.Ore.M
