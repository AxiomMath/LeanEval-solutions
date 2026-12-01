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
@[expose] def strG_5d (s : String) : List Int := s.toList.map HNData.letterOf

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `5d`: `r = [x, y]` with `|x| = 30` letters and `y` of 2236 letters (283 chunks) -/
theorem hnwG_5d : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] ∈ commutatorSet JH :=
  comm_of_check (PR_PW PR_Gab PR_GabI [-2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PW PR_Gab PR_GabI (strG_5d "aBaBababaBaBaBaBabababaBabaBab")) (PR_PWc [10, 10, 16, 12, 3, 14, 13, 16, 6, 2, 5, 7, 15, 16, 11, 1, 3, 4, 16, 8, 6, 1, 6, 7, 14, 3, 12, 3, 9, 10, 4, 4, 9, 6, 9, 10, 4, 4, 9, 2, 1, 7, 3, 6, 16, 1, 7, 5, 7, 15, 16, 11, 5, 4, 16, 8, 6, 1, 10, 10, 16, 12, 3, 9, 13, 13, 16, 6, 2, 5, 10, 6, 12, 13, 11, 1, 7, 15, 13, 1, 7, 2, 7, 15, 13, 1, 7, 1, 9, 10, 5, 14, 4, 9, 10, 10, 10, 16, 12, 3, 14, 13, 16, 6, 2, 11, 2, 13, 3, 1, 11, 9, 10, 16, 12, 3, 14, 13, 16, 6, 10, 7, 15, 16, 11, 1, 3, 4, 16, 8, 6, 1, 10, 10, 16, 12, 3, 13, 3, 12, 7, 10, 6, 12, 13, 11, 6, 7, 14, 13, 13, 16, 6, 2, 7, 10, 6, 2, 13, 13, 10, 2, 13, 9, 3, 12, 3, 9, 10, 4, 4, 9, 2, 1, 7, 15, 13, 1, 7, 5, 10, 6, 8, 4, 14, 1, 2, 1, 9, 2, 4, 4, 16, 8, 6, 9, 6, 7, 14, 3, 12, 7, 7, 15, 16, 11, 1, 12, 13, 11, 6, 7, 6, 1, 4, 8, 7, 1, 4, 1, 13, 13, 10, 2, 13, 9, 13, 13, 16, 6, 2, 7, 10, 6, 10, 12, 2, 8, 5, 9, 12, 13, 13, 13, 16, 6, 2, 5, 7, 15, 16, 11, 13, 13, 11, 1, 7, 15, 13, 1, 7, 5, 7, 15, 16, 11, 1, 1, 13, 13, 10, 2, 13, 1, 5, 9, 1, 8, 4, 17, 19, 17, 18] (by decide))
    (by decide +kernel)

end CFSG.LeanEval.Ore.HNW
