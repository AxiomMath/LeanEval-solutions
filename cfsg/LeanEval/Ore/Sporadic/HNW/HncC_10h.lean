module

public import LeanEval.Ore.Sporadic.HNW.ConjLem
public import LeanEval.Ore.Sporadic.HNE.Export

/-!
# HN: the conjugator from the `C(2B)` representative `w10h` to the class representative `10h`

`y · evalWord (hGen 4 ·) w10h · y⁻¹ = evalWord abg <rep word>` in `JH`: `y` is a word of 760 letters
(found with GAP in the 1 140 000-point model), checked on packed matrices through the chunk table.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore CFSG.KD.OrdHN

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjC_10h : ∃ y : JH, y * evalWord (fun i => HNData.hGen 4 i) HNE.w10h * y⁻¹ =
    evalWord HNData.abg [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1] :=
  ⟨_, conj_of_check (PR_PW PR_GH4 PR_GIH4 HNE.w10h) (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1])
    (PR_PWc [19, 7, 12, 16, 7, 15, 11, 6, 14, 6, 16, 11, 1, 9, 10, 7, 11, 16, 1, 11, 2, 15, 12, 3, 1, 7, 7, 16, 6, 2, 1, 4, 12, 16, 13, 13, 1, 16, 6, 2, 1, 4, 14, 13, 13, 1, 16, 6, 2, 1, 4, 12, 4, 16, 10, 2, 4, 16, 8, 14, 11, 15, 15, 8, 15, 16, 2, 5, 4, 9, 8, 6, 1, 13, 5, 4, 16, 16, 1, 1, 4, 13, 8, 7, 7, 1, 16, 11, 1, 9, 10, 10, 8, 7, 7, 17, 19, 17, 19, 17, 19, 17] (by decide)) (by decide +kernel)⟩

end CFSG.LeanEval.Ore.HNW
