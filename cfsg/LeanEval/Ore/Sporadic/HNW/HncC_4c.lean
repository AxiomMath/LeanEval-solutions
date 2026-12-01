module

public import LeanEval.Ore.Sporadic.HNW.ConjLem
public import LeanEval.Ore.Sporadic.HNE.Export

/-!
# HN: the conjugator from the `C(2B)` representative `w4c` to the class representative `4c`

`y · evalWord (hGen 4 ·) w4c · y⁻¹ = evalWord abg <rep word>` in `JH`: `y` is a word of 2365 letters
(found with GAP in the 1 140 000-point model), checked on packed matrices through the chunk table.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore CFSG.KD.OrdHN

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjC_4c : ∃ y : JH, y * evalWord (fun i => HNData.hGen 4 i) HNE.w4c * y⁻¹ =
    evalWord HNData.abg [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] :=
  ⟨_, conj_of_check (PR_PW PR_GH4 PR_GIH4 HNE.w4c) (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PWc [16, 13, 13, 1, 4, 4, 16, 8, 6, 9, 16, 13, 13, 1, 15, 10, 16, 8, 1, 9, 10, 7, 15, 16, 11, 1, 16, 10, 15, 4, 1, 13, 1, 5, 5, 6, 11, 1, 9, 10, 4, 4, 9, 10, 16, 13, 13, 1, 16, 10, 10, 2, 13, 4, 4, 4, 13, 8, 7, 7, 1, 10, 10, 16, 12, 3, 13, 8, 7, 7, 1, 16, 5, 16, 2, 9, 16, 2, 1, 7, 11, 10, 16, 12, 3, 2, 2, 4, 11, 1, 8, 10, 10, 10, 16, 12, 3, 9, 8, 7, 7, 11, 10, 16, 12, 3, 9, 13, 13, 16, 6, 2, 13, 4, 4, 4, 9, 8, 7, 7, 13, 2, 13, 3, 1, 11, 15, 13, 13, 1, 16, 10, 10, 2, 13, 4, 4, 4, 13, 8, 7, 7, 1, 10, 10, 16, 12, 3, 13, 8, 7, 7, 1, 16, 5, 16, 2, 9, 16, 2, 1, 7, 11, 10, 16, 12, 3, 2, 2, 4, 11, 1, 8, 10, 10, 10, 16, 12, 3, 9, 8, 7, 7, 11, 10, 16, 12, 3, 9, 13, 13, 16, 6, 2, 13, 4, 4, 4, 9, 8, 7, 7, 13, 2, 13, 3, 1, 11, 10, 9, 11, 5, 10, 13, 13, 16, 6, 2, 13, 4, 4, 4, 14, 13, 16, 6, 2, 5, 7, 15, 16, 11, 1, 15, 10, 10, 2, 13, 4, 4, 4, 15, 1, 7, 2, 1, 14, 15, 10, 10, 2, 15, 4, 4, 4, 13, 8, 7, 7, 9, 10, 10, 16, 12, 3, 9, 13, 13, 16, 6, 2, 15, 4, 14, 8, 1, 9, 2, 7, 7, 15, 16, 11, 1, 3, 4, 16, 8, 6, 1, 14, 10, 1, 14, 9, 17, 19, 17, 19, 17] (by decide)) (by decide +kernel)⟩

end CFSG.LeanEval.Ore.HNW
