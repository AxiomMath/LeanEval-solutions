module

public import LeanEval.Ore.Sporadic.HNW.ConjLem
public import LeanEval.Ore.Sporadic.HNE.Export

/-!
# HN: the conjugator from the `C(2B)` representative `w20a` to the class representative `20a`

`y · evalWord (hGen 4 ·) w20a · y⁻¹ = evalWord abg <rep word>` in `JH`: `y` is a word of 2413 letters
(found with GAP in the 1 140 000-point model), checked on packed matrices through the chunk table.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore CFSG.KD.OrdHN

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjC_20a : ∃ y : JH, y * evalWord (fun i => HNData.hGen 4 i) HNE.w20a * y⁻¹ =
    evalWord HNData.abg [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1] :=
  ⟨_, conj_of_check (PR_PW PR_GH4 PR_GIH4 HNE.w20a) (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1])
    (PR_PWc [16, 2, 12, 16, 12, 16, 8, 15, 16, 2, 5, 4, 13, 11, 6, 14, 6, 16, 11, 1, 9, 10, 7, 15, 16, 2, 1, 7, 9, 16, 13, 13, 1, 16, 10, 10, 2, 15, 4, 4, 4, 9, 6, 13, 12, 15, 13, 14, 14, 11, 1, 9, 10, 7, 15, 16, 2, 9, 16, 2, 5, 4, 13, 8, 7, 7, 1, 16, 11, 1, 9, 10, 14, 8, 7, 7, 1, 16, 13, 13, 1, 16, 10, 10, 2, 13, 4, 4, 4, 9, 6, 13, 12, 15, 13, 14, 14, 11, 1, 9, 10, 7, 15, 16, 2, 9, 16, 2, 5, 4, 13, 8, 7, 7, 1, 16, 11, 1, 9, 10, 14, 8, 7, 7, 1, 16, 13, 13, 1, 16, 10, 10, 2, 13, 4, 4, 4, 11, 15, 16, 3, 16, 2, 8, 7, 7, 9, 16, 13, 13, 1, 16, 6, 2, 1, 4, 12, 16, 11, 1, 9, 10, 7, 7, 7, 9, 16, 11, 1, 9, 10, 10, 6, 13, 12, 15, 13, 14, 14, 11, 1, 9, 10, 7, 15, 16, 2, 9, 16, 2, 5, 4, 13, 8, 7, 7, 1, 16, 11, 1, 9, 10, 14, 8, 7, 7, 1, 16, 13, 13, 1, 16, 10, 10, 2, 13, 4, 4, 4, 9, 6, 13, 12, 15, 13, 14, 14, 11, 1, 9, 10, 7, 15, 16, 2, 9, 16, 2, 5, 4, 13, 8, 7, 7, 1, 16, 11, 1, 9, 10, 14, 8, 7, 7, 1, 16, 13, 13, 1, 16, 10, 10, 2, 13, 4, 4, 4, 11, 15, 16, 3, 16, 2, 8, 7, 7, 9, 16, 13, 13, 1, 16, 6, 2, 1, 4, 12, 16, 11, 1, 9, 10, 7, 7, 7, 9, 16, 11, 1, 9, 10, 17, 18, 17, 19, 17] (by decide)) (by decide +kernel)⟩

end CFSG.LeanEval.Ore.HNW
