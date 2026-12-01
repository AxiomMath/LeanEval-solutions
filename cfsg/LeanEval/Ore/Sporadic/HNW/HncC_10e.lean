module

public import LeanEval.Ore.Sporadic.HNW.ConjLem
public import LeanEval.Ore.Sporadic.HNE.Export

/-!
# HN: the conjugator from the `C(2B)` representative `w10e` to the class representative `10e`

`y · evalWord (hGen 4 ·) w10e · y⁻¹ = evalWord abg <rep word>` in `JH`: `y` is a word of 1719 letters
(found with GAP in the 1 140 000-point model), checked on packed matrices through the chunk table.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore CFSG.KD.OrdHN

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem conjC_10e : ∃ y : JH, y * evalWord (fun i => HNData.hGen 4 i) HNE.w10e * y⁻¹ =
    evalWord HNData.abg [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] :=
  ⟨_, conj_of_check (PR_PW PR_GH4 PR_GIH4 HNE.w10e) (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PWc [14, 7, 12, 16, 14, 15, 8, 6, 1, 13, 13, 15, 12, 3, 1, 7, 11, 10, 10, 2, 15, 12, 3, 1, 7, 11, 10, 16, 8, 1, 2, 2, 1, 4, 12, 16, 11, 1, 9, 10, 7, 7, 7, 1, 16, 13, 13, 1, 15, 10, 10, 14, 9, 8, 14, 10, 12, 12, 6, 2, 1, 4, 14, 13, 16, 4, 1, 16, 4, 9, 7, 9, 16, 13, 13, 1, 15, 6, 2, 1, 4, 12, 16, 13, 13, 1, 15, 10, 10, 2, 15, 4, 4, 4, 9, 8, 7, 7, 5, 14, 16, 6, 15, 4, 15, 13, 13, 1, 16, 10, 10, 2, 15, 12, 3, 1, 7, 7, 16, 6, 2, 1, 4, 14, 13, 13, 1, 16, 6, 2, 1, 4, 4, 12, 9, 8, 14, 10, 12, 12, 6, 2, 1, 4, 14, 13, 16, 4, 1, 16, 4, 9, 7, 9, 16, 13, 13, 1, 15, 6, 2, 1, 4, 12, 16, 13, 13, 1, 15, 10, 10, 2, 15, 4, 4, 4, 9, 8, 7, 7, 5, 14, 16, 6, 15, 4, 15, 13, 13, 1, 16, 10, 10, 2, 15, 12, 3, 1, 7, 7, 16, 6, 2, 1, 4, 14, 13, 13, 1, 16, 6, 2, 1, 4, 17, 18, 17, 18, 17, 19, 17] (by decide)) (by decide +kernel)⟩

end CFSG.LeanEval.Ore.HNW
