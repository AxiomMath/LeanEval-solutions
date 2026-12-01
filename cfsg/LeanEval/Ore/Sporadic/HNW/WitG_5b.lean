module

public import LeanEval.Ore.Sporadic.HNW.Chunk
public import LeanEval.Ore.Sporadic.HNData.Max

/-!
# HN: direct Gow-type commutator witnesses `r = [x, y]`

`x` is a short word and `y` a long word in `a, b` (found with GAP in the 1 140 000-point permutation
model: `x⁻¹` and `x⁻¹ r` are conjugate, via `y`), checked on packed matrices by `x y = r y x`.
`y` is evaluated through the chunk table of `Chunk.lean`.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore CFSG.KD.OrdHN

/-- word given as a string over `a b B` -/
@[expose] def strG_5b (s : String) : List Int := s.toList.map HNData.letterOf

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `5b`: `r = [x, y]` with `|x| = 12` letters and `y` of 4017 letters (503 chunks) -/
theorem hnwG_5b : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1] ∈ commutatorSet JH :=
  comm_of_check (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PW PR_Gab PR_GabI (strG_5b "abaBaBaBabaB")) (PR_PWc [19, 14, 9, 9, 13, 8, 14, 13, 16, 14, 14, 16, 10, 14, 13, 16, 14, 14, 16, 10, 16, 13, 16, 14, 14, 16, 10, 5, 7, 14, 3, 12, 7, 16, 15, 6, 16, 4, 7, 8, 16, 9, 16, 13, 16, 14, 14, 16, 10, 16, 13, 8, 7, 13, 13, 16, 6, 7, 9, 16, 12, 12, 16, 4, 16, 3, 4, 13, 16, 14, 14, 16, 10, 8, 10, 6, 7, 15, 16, 15, 15, 16, 13, 8, 15, 16, 15, 15, 16, 13, 8, 15, 16, 15, 15, 16, 13, 12, 13, 11, 6, 7, 10, 10, 16, 12, 12, 16, 4, 16, 10, 16, 12, 12, 16, 4, 16, 10, 16, 12, 12, 16, 4, 16, 3, 12, 15, 13, 16, 14, 14, 16, 10, 8, 10, 2, 15, 16, 15, 15, 16, 13, 12, 13, 11, 6, 7, 14, 3, 12, 7, 10, 6, 12, 8, 16, 11, 16, 2, 12, 12, 8, 13, 8, 15, 16, 15, 15, 16, 13, 8, 15, 4, 4, 7, 15, 16, 3, 4, 13, 16, 14, 14, 16, 10, 8, 10, 2, 15, 16, 15, 15, 16, 13, 12, 13, 3, 4, 16, 8, 8, 16, 8, 15, 4, 16, 8, 8, 16, 8, 15, 4, 16, 8, 8, 16, 8, 15, 6, 7, 14, 3, 12, 13, 13, 16, 14, 14, 16, 10, 16, 13, 16, 14, 14, 16, 10, 16, 13, 16, 14, 14, 16, 10, 8, 10, 6, 8, 15, 16, 15, 15, 16, 13, 12, 13, 1, 16, 8, 8, 16, 8, 15, 6, 7, 14, 3, 12, 7, 10, 6, 12, 13, 11, 14, 12, 8, 14, 16, 9, 14, 14, 4, 15, 4, 16, 8, 8, 16, 8, 15, 4, 16, 10, 2, 4, 16, 8, 10, 2, 15, 16, 15, 15, 16, 13, 12, 13, 1, 16, 8, 8, 16, 8, 15, 6, 7, 10, 10, 16, 12, 12, 16, 4, 16, 10, 16, 12, 12, 16, 4, 16, 10, 16, 12, 12, 16, 4, 16, 3, 12, 7, 10, 6, 7, 15, 16, 15, 15, 16, 13, 8, 15, 16, 15, 15, 16, 13, 8, 15, 16, 15, 15, 16, 13, 12, 13, 11, 4, 16, 8, 8, 16, 8, 15, 6, 7, 9, 16, 12, 12, 16, 4, 16, 3, 12, 7, 10, 6, 12, 13, 11, 6, 7, 14, 3, 4, 13, 8, 7, 13, 13, 16, 6, 7, 9, 16, 12, 12, 16, 4, 16, 3, 4, 13, 16, 14, 14, 16, 10, 8, 10, 6, 7, 15, 16, 15, 15, 16, 13, 8, 15, 16, 15, 15, 16, 13, 8, 15, 16, 15, 15, 16, 13, 12, 13, 11, 6, 7, 10, 10, 16, 13, 9, 10, 16, 12, 13, 1, 16, 8, 8, 16, 8, 15, 6, 7, 9, 16, 12, 12, 16, 4, 16, 3, 12, 13, 13, 16, 14, 14, 16, 10, 16, 13, 16, 14, 14, 16, 10, 16, 13, 16, 14, 14, 16, 10, 8, 10, 6, 12, 13, 11] (by decide))
    (by decide +kernel)

end CFSG.LeanEval.Ore.HNW
