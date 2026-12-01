module

public import LeanEval.Ore.Sporadic.HNW.ConjLem
public import LeanEval.Ore.Sporadic.HNE.Export

/-!
# HN: the conjugator from the `C(2B)` representative `w20e` to the class representative `20e`

`y · evalWord (hGen 4 ·) w20e · y⁻¹ = evalWord abg <rep word>` in `JH`: `y` is a word of 2875 letters
(found with GAP in the 1 140 000-point model), checked on packed matrices through the chunk table.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore CFSG.KD.OrdHN

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjC_20e : ∃ y : JH, y * evalWord (fun i => HNData.hGen 4 i) HNE.w20e * y⁻¹ =
    evalWord HNData.abg [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] :=
  ⟨_, conj_of_check (PR_PW PR_GH4 PR_GIH4 HNE.w20e) (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PWc [19, 3, 11, 3, 6, 15, 10, 10, 2, 7, 7, 15, 16, 11, 1, 16, 10, 10, 2, 13, 4, 16, 16, 1, 1, 4, 14, 13, 16, 6, 2, 15, 4, 14, 8, 1, 9, 2, 9, 9, 11, 5, 2, 1, 4, 8, 7, 1, 4, 16, 10, 10, 2, 15, 4, 4, 4, 9, 8, 7, 7, 9, 16, 13, 13, 1, 3, 4, 16, 8, 6, 9, 16, 13, 13, 1, 15, 10, 15, 4, 1, 16, 4, 1, 13, 5, 4, 16, 8, 6, 3, 3, 7, 5, 2, 15, 3, 16, 10, 10, 2, 15, 4, 4, 4, 9, 8, 7, 7, 9, 16, 13, 13, 1, 3, 4, 16, 8, 6, 9, 16, 13, 13, 1, 15, 10, 15, 4, 1, 16, 4, 1, 13, 5, 4, 16, 8, 6, 3, 3, 7, 5, 2, 15, 3, 4, 4, 16, 8, 6, 1, 16, 13, 13, 5, 4, 16, 8, 6, 1, 10, 10, 16, 12, 3, 9, 8, 7, 7, 1, 16, 13, 13, 9, 4, 9, 6, 1, 5, 14, 10, 10, 2, 15, 4, 4, 4, 9, 8, 7, 7, 9, 16, 13, 13, 1, 3, 4, 16, 8, 6, 9, 16, 13, 13, 1, 15, 10, 15, 4, 1, 16, 4, 1, 13, 5, 4, 16, 8, 6, 3, 3, 7, 5, 2, 15, 3, 4, 4, 16, 8, 6, 1, 16, 13, 13, 5, 4, 16, 8, 6, 1, 10, 10, 16, 12, 3, 9, 8, 7, 7, 1, 16, 13, 13, 9, 4, 9, 6, 1, 5, 14, 10, 10, 2, 15, 4, 4, 4, 9, 8, 7, 7, 9, 16, 13, 13, 1, 3, 4, 16, 8, 6, 9, 16, 13, 13, 1, 15, 10, 15, 4, 1, 16, 4, 1, 13, 5, 4, 16, 8, 6, 3, 3, 7, 5, 2, 15, 5, 7, 7, 1, 16, 13, 13, 1, 4, 4, 16, 8, 6, 1, 10, 10, 16, 12, 3, 9, 8, 7, 7, 1, 16, 5, 16, 2, 1, 7, 9, 3, 11, 3, 6, 3, 4, 16, 8, 6, 1, 16, 5, 16, 2, 1, 7, 5, 14, 9, 9, 10, 17, 18] (by decide)) (by decide +kernel)⟩

end CFSG.LeanEval.Ore.HNW
