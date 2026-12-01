module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyCode

/-!
# Hy certificate: the Sylow `3`-subgroup `P3` and its conjugator table
-/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3 (Wc mm cMat cId)

theorem sgW_letters : ∀ w ∈ sgW, ∀ l ∈ w, l < 6 := by decide +kernel

theorem tree_ok : tList.length = 81 ∧ tList.getD 0 0 = cId ∧
    (∀ n < 81, 0 < n → tPar.getD n 0 < n ∧ tLab.getD n 0 < sgW.length ∧
      tList.getD n 0 = mm (tList.getD (tPar.getD n 0) 0) (csL.getD (tLab.getD n 0) 0)) ∧
    tList.Nodup ∧
    (∀ n < 81, ∀ i < sgW.length, (tIdx.getD n []).getD i 0 < 81 ∧
      mm (tList.getD n 0) (csL.getD i 0) = tList.getD ((tIdx.getD n []).getD i 0) 0) := by
  decide +kernel

theorem tab_ok : ∀ t ∈ tTab, t.1 < 81 ∧ t.2.1 < 4 ∧ (∀ l ∈ t.2.2, l < 6) ∧
    mm (Hc t.2.2) (tList.getD t.1 0) = mm (cAL.getD t.2.1 0) (Hc t.2.2) := by
  decide +kernel

theorem tab_cover : ∀ n < 81, tList.getD n 0 ≠ cId →
    mm (mm (tList.getD n 0) (tList.getD n 0)) (tList.getD n 0) = cId → ∃ t ∈ tTab, t.1 = n := by
  decide +kernel

end CFSG.LeanEval.Ore.M
