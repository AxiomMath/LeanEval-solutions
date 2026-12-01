module

public import LeanEval.Ore.Sporadic.HNW.ConjLem
public import LeanEval.Ore.Sporadic.HNE.Export

/-!
# HN: the conjugator from the `C(2B)` representative `w30b` to the class representative `30b`

`y · evalWord (hGen 4 ·) w30b · y⁻¹ = evalWord abg <rep word>` in `JH`: `y` is a word of 2680 letters
(found with GAP in the 1 140 000-point model), checked on packed matrices through the chunk table.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore CFSG.KD.OrdHN

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjC_30b : ∃ y : JH, y * evalWord (fun i => HNData.hGen 4 i) HNE.w30b * y⁻¹ =
    evalWord HNData.abg [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1] :=
  ⟨_, conj_of_check (PR_PW PR_GH4 PR_GIH4 HNE.w30b) (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PWc [10, 14, 8, 3, 6, 7, 7, 9, 6, 12, 11, 12, 15, 10, 16, 8, 1, 14, 1, 15, 6, 2, 1, 4, 14, 13, 13, 1, 15, 6, 2, 1, 4, 14, 13, 13, 1, 16, 10, 10, 2, 15, 4, 4, 4, 9, 8, 7, 7, 5, 14, 16, 6, 15, 4, 15, 13, 13, 1, 16, 10, 10, 2, 15, 12, 3, 1, 7, 7, 16, 6, 2, 1, 4, 14, 13, 13, 1, 16, 6, 2, 1, 4, 4, 12, 9, 8, 14, 10, 12, 12, 6, 2, 1, 4, 14, 13, 16, 4, 1, 16, 4, 9, 7, 9, 16, 13, 13, 1, 15, 6, 2, 1, 4, 12, 16, 13, 13, 1, 15, 10, 10, 2, 15, 4, 4, 4, 9, 8, 7, 7, 5, 14, 16, 6, 15, 4, 15, 13, 13, 1, 16, 10, 10, 2, 15, 12, 3, 1, 7, 7, 16, 6, 2, 1, 4, 14, 13, 13, 1, 16, 6, 2, 1, 4, 4, 12, 9, 8, 14, 10, 12, 12, 6, 2, 1, 4, 14, 13, 16, 4, 1, 16, 4, 9, 7, 9, 16, 13, 13, 1, 15, 6, 2, 1, 4, 12, 16, 13, 13, 1, 15, 10, 10, 2, 15, 4, 4, 4, 9, 8, 7, 7, 5, 14, 16, 6, 15, 4, 15, 13, 13, 1, 16, 10, 10, 2, 15, 12, 3, 1, 7, 7, 16, 6, 2, 1, 4, 14, 13, 13, 1, 16, 6, 2, 1, 4, 12, 6, 12, 11, 12, 10, 15, 16, 3, 16, 2, 8, 7, 7, 9, 16, 13, 13, 1, 16, 6, 2, 1, 4, 12, 16, 11, 1, 9, 10, 7, 7, 7, 9, 16, 11, 1, 9, 10, 10, 10, 16, 13, 9, 10, 16, 12, 7, 6, 8, 16, 4, 16, 16, 1, 11, 2, 13, 12, 3, 1, 7, 11, 10, 16, 8, 1, 9, 2, 15, 4, 4, 4, 9, 8, 6, 1, 13, 13, 13, 4, 4, 4, 13, 11, 6, 14, 14] (by decide)) (by decide +kernel)⟩

end CFSG.LeanEval.Ore.HNW
