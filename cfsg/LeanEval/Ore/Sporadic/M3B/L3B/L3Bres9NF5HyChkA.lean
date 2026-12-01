module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyCode

/-!
# Hy certificates: letters, codes of `y1` and `repA k`, commutation with `y1`
-/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3 (Wc mm cMat cId)

theorem wY1_letters : ∀ l ∈ wY1, l ∈ [1, 2, 3, -1, -2, -3] := by decide +kernel

theorem wA_letters : ∀ k < 4, ∀ l ∈ [wA0, wA1, wA2, wA3].getD k [], l ∈ [1, 2, 3, -1, -2, -3] := by
  decide +kernel

theorem cY1_ok : Wc wY1 = cY1 := by decide +kernel

theorem cAL_ok : ∀ k < 4, Wc ([wA0, wA1, wA2, wA3].getD k []) = cAL.getD k 0 := by decide +kernel

theorem hLetters : ∀ l < 6, ∀ x ∈ (if l < 3 then hWd l else invW (hWd (l - 3))),
    x ∈ [1, 2, 3, -1, -2, -3] := by decide +kernel

theorem hEl_comm_code : ∀ l < 6, mm (cHL.getD l 0) cY1 = mm cY1 (cHL.getD l 0) := by
  decide +kernel

theorem Y1mat_code : cMat Y1mat = cY1 := by decide +kernel

theorem cY1_sq : mm cY1 cY1 = cId := by decide +kernel

theorem cY1_ne : cY1 ≠ cId := by decide +kernel

theorem V0_code : cMat V0mat = cV0 := by decide +kernel

end CFSG.LeanEval.Ore.M
