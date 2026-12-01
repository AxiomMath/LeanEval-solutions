module

public import LeanEval.Ore.Sporadic.HNW.ConjLem
public import LeanEval.Ore.Sporadic.HNE.Export

/-!
# HN: the conjugator from the `C(2B)` representative `w10c` to the class representative `10c`

`y · evalWord (hGen 4 ·) w10c · y⁻¹ = evalWord abg <rep word>` in `JH`: `y` is a word of 2863 letters
(found with GAP in the 1 140 000-point model), checked on packed matrices through the chunk table.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore CFSG.KD.OrdHN

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjC_10c : ∃ y : JH, y * evalWord (fun i => HNData.hGen 4 i) HNE.w10c * y⁻¹ =
    evalWord HNData.abg [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1] :=
  ⟨_, conj_of_check (PR_PW PR_GH4 PR_GIH4 HNE.w10c) (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1])
    (PR_PWc [10, 14, 16, 1, 3, 12, 4, 4, 4, 9, 11, 6, 14, 6, 16, 11, 1, 9, 10, 7, 15, 16, 2, 5, 4, 13, 8, 6, 1, 13, 5, 4, 4, 4, 13, 8, 6, 1, 13, 13, 15, 12, 3, 1, 7, 7, 16, 10, 10, 2, 13, 4, 4, 4, 13, 8, 7, 7, 9, 16, 13, 13, 1, 7, 2, 16, 11, 4, 8, 8, 12, 3, 1, 7, 11, 10, 16, 8, 1, 15, 8, 1, 14, 1, 16, 10, 10, 2, 13, 12, 3, 1, 7, 7, 16, 10, 10, 2, 13, 4, 4, 4, 13, 8, 7, 7, 1, 16, 13, 13, 1, 12, 7, 6, 8, 4, 14, 16, 6, 15, 4, 15, 13, 13, 1, 16, 10, 10, 2, 15, 12, 3, 1, 7, 7, 16, 6, 2, 1, 4, 14, 13, 13, 1, 16, 6, 2, 1, 4, 4, 12, 9, 8, 14, 10, 12, 12, 6, 2, 1, 4, 14, 13, 16, 4, 1, 16, 4, 9, 7, 9, 16, 13, 13, 1, 15, 6, 2, 1, 4, 12, 16, 13, 13, 1, 15, 10, 10, 2, 15, 4, 4, 4, 9, 8, 7, 7, 5, 14, 16, 6, 15, 4, 15, 13, 13, 1, 16, 10, 10, 2, 15, 12, 3, 1, 7, 7, 16, 6, 2, 1, 4, 14, 13, 13, 1, 16, 6, 2, 1, 4, 4, 12, 9, 8, 14, 10, 12, 12, 6, 2, 1, 4, 14, 13, 16, 4, 1, 16, 4, 9, 7, 9, 16, 13, 13, 1, 15, 6, 2, 1, 4, 12, 16, 13, 13, 1, 15, 10, 10, 2, 15, 4, 4, 4, 9, 8, 7, 7, 5, 14, 16, 6, 15, 4, 15, 13, 13, 1, 16, 10, 10, 2, 15, 12, 3, 1, 7, 7, 16, 6, 2, 1, 4, 14, 13, 13, 1, 16, 6, 2, 1, 4, 4, 4, 16, 10, 2, 4, 16, 8, 14, 11, 15, 15, 8, 15, 16, 2, 5, 4, 9, 8, 6, 1, 13, 5, 4, 16, 16, 1, 1, 4, 13, 8, 7, 7, 1, 16, 11, 1, 9, 10, 10, 8, 7, 7, 17, 19, 17, 19, 17, 19, 17] (by decide)) (by decide +kernel)⟩

end CFSG.LeanEval.Ore.HNW
