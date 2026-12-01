module

public import LeanEval.Ore.Sporadic.HNW.ConjLem
public import LeanEval.Ore.Sporadic.HNE.Export

/-!
# HN: the conjugator from the `C(2B)` representative `w12c` to the class representative `12c`

`y · evalWord (hGen 4 ·) w12c · y⁻¹ = evalWord abg <rep word>` in `JH`: `y` is a word of 1721 letters
(found with GAP in the 1 140 000-point model), checked on packed matrices through the chunk table.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore CFSG.KD.OrdHN

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjC_12c : ∃ y : JH, y * evalWord (fun i => HNData.hGen 4 i) HNE.w12c * y⁻¹ =
    evalWord HNData.abg [-2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] :=
  ⟨_, conj_of_check (PR_PW PR_GH4 PR_GIH4 HNE.w12c) (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1])
    (PR_PWc [19, 3, 11, 3, 6, 3, 4, 16, 8, 6, 1, 16, 13, 13, 5, 4, 16, 8, 6, 1, 10, 10, 16, 12, 3, 9, 8, 7, 7, 1, 16, 13, 13, 9, 4, 9, 6, 1, 5, 4, 2, 6, 10, 3, 16, 13, 13, 1, 16, 10, 10, 2, 13, 4, 4, 4, 13, 8, 7, 7, 1, 10, 10, 16, 12, 3, 13, 8, 7, 7, 1, 16, 5, 16, 2, 9, 16, 2, 1, 7, 11, 10, 16, 12, 3, 2, 2, 4, 11, 1, 8, 10, 10, 10, 16, 12, 3, 9, 8, 7, 7, 11, 10, 16, 12, 3, 9, 13, 13, 16, 6, 2, 13, 4, 4, 4, 9, 8, 7, 7, 13, 2, 13, 3, 1, 11, 10, 9, 11, 5, 10, 13, 13, 16, 6, 2, 13, 4, 4, 4, 14, 13, 16, 6, 2, 5, 7, 15, 16, 11, 1, 15, 10, 10, 2, 13, 4, 4, 4, 15, 1, 7, 2, 1, 6, 8, 7, 7, 1, 16, 13, 13, 1, 3, 4, 16, 8, 6, 1, 16, 13, 13, 1, 3, 4, 16, 8, 6, 1, 16, 5, 16, 2, 1, 7, 9, 3, 11, 3, 6, 15, 10, 15, 4, 1, 13, 1, 5, 5, 6, 11, 9, 5, 8, 7, 4] (by decide)) (by decide +kernel)⟩

end CFSG.LeanEval.Ore.HNW
