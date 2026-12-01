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
@[expose] def strG_8a (s : String) : List Int := s.toList.map HNData.letterOf

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `8a`: `r = [x, y]` with `|x| = 17` letters and `y` of 3520 letters (440 chunks) -/
theorem hnwG_8a : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1] ∈ commutatorSet JH :=
  comm_of_check (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1, -2, 1, 2, 1, 2, 1])
    (PR_PW PR_Gab PR_GabI (strG_8a "abaBaBaBababaBaba")) (PR_PWc [15, 13, 8, 16, 14, 8, 15, 4, 4, 7, 15, 16, 3, 4, 13, 16, 14, 14, 16, 10, 8, 10, 2, 15, 16, 15, 15, 16, 13, 12, 13, 3, 4, 16, 8, 8, 16, 8, 15, 4, 16, 8, 8, 16, 8, 15, 4, 16, 8, 8, 16, 8, 15, 6, 7, 14, 3, 12, 13, 13, 16, 14, 14, 16, 10, 5, 7, 9, 16, 12, 12, 16, 4, 16, 3, 4, 13, 16, 14, 14, 16, 10, 3, 16, 8, 8, 16, 8, 7, 6, 7, 14, 3, 12, 5, 16, 15, 6, 16, 4, 7, 8, 16, 9, 16, 13, 16, 14, 14, 16, 10, 16, 13, 8, 7, 13, 13, 16, 6, 7, 9, 16, 12, 12, 16, 4, 16, 3, 4, 13, 16, 14, 14, 16, 10, 8, 10, 6, 7, 15, 16, 15, 15, 16, 13, 8, 15, 16, 15, 15, 16, 13, 8, 15, 16, 15, 15, 16, 13, 12, 13, 11, 6, 7, 10, 10, 16, 12, 12, 16, 4, 16, 10, 16, 12, 12, 16, 4, 16, 10, 16, 12, 12, 16, 4, 16, 3, 12, 15, 13, 16, 14, 14, 16, 10, 8, 10, 2, 15, 16, 15, 15, 16, 13, 12, 13, 11, 6, 7, 14, 3, 12, 7, 10, 2, 11, 16, 14, 16, 14, 13, 8, 7, 13, 13, 16, 6, 7, 9, 16, 12, 12, 16, 4, 16, 3, 4, 13, 16, 14, 14, 16, 10, 8, 10, 6, 7, 15, 16, 15, 15, 16, 13, 8, 15, 16, 15, 15, 16, 13, 8, 15, 16, 15, 15, 16, 13, 12, 13, 11, 4, 16, 8, 8, 16, 8, 15, 6, 7, 10, 10, 16, 12, 12, 16, 4, 16, 3, 12, 5, 10, 6, 11, 13, 3, 6, 7, 10, 3, 12, 13, 5, 16, 12, 16, 12, 10, 16, 13, 9, 10, 16, 12, 13, 1, 16, 8, 8, 16, 8, 15, 6, 7, 9, 16, 12, 12, 16, 4, 16, 3, 12, 13, 13, 16, 14, 14, 16, 10, 16, 13, 16, 14, 14, 16, 10, 16, 13, 16, 14, 14, 16, 10, 8, 10, 6, 8, 15, 16, 15, 15, 16, 13, 12, 13, 3, 4, 16, 8, 8, 16, 8, 15, 6, 7, 10, 3, 12, 5, 10, 6, 11, 13, 3, 4, 16, 10, 2, 4, 16, 8, 10, 2, 15, 16, 15, 15, 16, 13, 12, 13, 1, 16, 8, 8, 16, 8, 15, 6, 7, 10, 10, 16, 12, 12, 16, 4, 16, 10, 16, 12, 12, 16, 4, 16, 10, 16, 12, 12, 16, 4, 16, 3, 12, 7, 10, 6, 11, 13, 3] (by decide))
    (by decide +kernel)

end CFSG.LeanEval.Ore.HNW
