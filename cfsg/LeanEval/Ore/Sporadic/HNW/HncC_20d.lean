module

public import LeanEval.Ore.Sporadic.HNW.ConjLem
public import LeanEval.Ore.Sporadic.HNE.Export

/-!
# HN: the conjugator from the `C(2B)` representative `w20d` to the class representative `20d`

`y · evalWord (hGen 4 ·) w20d · y⁻¹ = evalWord abg <rep word>` in `JH`: `y` is a word of 1337 letters
(found with GAP in the 1 140 000-point model), checked on packed matrices through the chunk table.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore CFSG.KD.OrdHN

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjC_20d : ∃ y : JH, y * evalWord (fun i => HNData.hGen 4 i) HNE.w20d * y⁻¹ =
    evalWord HNData.abg [-2, 1, 2, 1, 2, 1] :=
  ⟨_, conj_of_check (PR_PW PR_GH4 PR_GIH4 HNE.w20d) (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, 2, 1])
    (PR_PWc [10, 10, 16, 12, 3, 9, 8, 7, 7, 11, 10, 16, 12, 3, 9, 13, 13, 16, 6, 2, 13, 4, 4, 4, 9, 8, 7, 7, 13, 2, 13, 3, 1, 11, 15, 13, 13, 1, 16, 10, 10, 2, 13, 4, 4, 4, 13, 8, 7, 7, 1, 10, 10, 16, 12, 3, 13, 8, 7, 7, 1, 16, 5, 16, 2, 9, 16, 2, 1, 7, 11, 10, 16, 12, 3, 2, 2, 4, 11, 1, 8, 10, 10, 10, 16, 12, 3, 9, 8, 7, 7, 11, 10, 16, 12, 3, 9, 13, 13, 16, 6, 2, 13, 4, 4, 4, 9, 8, 7, 7, 13, 2, 13, 3, 1, 11, 10, 9, 11, 5, 10, 8, 7, 7, 1, 16, 13, 13, 1, 15, 10, 10, 2, 15, 4, 4, 4, 9, 13, 13, 16, 14, 16, 16, 1, 11, 2, 9, 9, 11, 5, 10, 8, 11, 16, 1, 13, 16, 1, 1, 4, 7, 11, 10, 5, 7, 5, 17] (by decide)) (by decide +kernel)⟩

end CFSG.LeanEval.Ore.HNW
