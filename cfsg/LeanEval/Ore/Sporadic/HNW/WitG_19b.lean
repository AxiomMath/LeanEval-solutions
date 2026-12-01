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
@[expose] def strG_19b (s : String) : List Int := s.toList.map HNData.letterOf

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `19b`: `r = [x, y]` with `|x| = 22` letters and `y` of 3334 letters (422 chunks) -/
theorem hnwG_19b : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1] ∈ commutatorSet JH :=
  comm_of_check (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1, -2, 1, -2, 1, 2, 1])
    (PR_PW PR_Gab PR_GabI (strG_19b "baBaBaBaBaBaBababaBaba")) (PR_PWc [19, 6, 7, 10, 3, 12, 1, 4, 1, 3, 3, 1, 7, 1, 4, 1, 3, 3, 1, 7, 1, 4, 1, 3, 3, 1, 7, 7, 10, 6, 9, 2, 1, 2, 2, 1, 16, 13, 3, 13, 1, 9, 9, 1, 9, 8, 7, 2, 1, 4, 8, 7, 1, 4, 12, 13, 3, 6, 7, 2, 7, 1, 5, 5, 1, 13, 1, 7, 1, 5, 5, 1, 13, 1, 7, 1, 5, 5, 1, 13, 13, 3, 12, 1, 4, 1, 3, 3, 1, 15, 10, 6, 9, 2, 1, 2, 2, 1, 16, 13, 3, 1, 7, 15, 13, 1, 7, 7, 10, 6, 12, 13, 11, 6, 7, 14, 3, 12, 1, 4, 1, 3, 3, 1, 7, 7, 10, 6, 9, 2, 1, 2, 2, 1, 4, 11, 13, 3, 13, 1, 9, 9, 1, 9, 2, 13, 1, 9, 9, 1, 9, 2, 13, 1, 9, 9, 1, 9, 10, 6, 7, 2, 7, 1, 5, 5, 1, 13, 4, 12, 1, 4, 1, 3, 3, 1, 15, 10, 6, 1, 13, 13, 10, 2, 13, 5, 1, 5, 1, 11, 10, 6, 7, 10, 3, 12, 5, 10, 6, 11, 13, 3, 6, 7, 2, 7, 1, 5, 5, 1, 13, 4, 12, 1, 4, 1, 3, 3, 1, 7, 5, 10, 6, 9, 2, 1, 2, 2, 1, 4, 9, 2, 1, 2, 2, 1, 4, 9, 2, 1, 2, 2, 1, 4, 12, 13, 3, 6, 7, 2, 7, 1, 5, 5, 1, 13, 1, 7, 1, 5, 5, 1, 13, 1, 7, 1, 5, 5, 1, 13, 13, 3, 12, 1, 4, 1, 3, 3, 1, 15, 10, 6, 9, 2, 1, 2, 2, 1, 16, 13, 3, 1, 7, 15, 13, 1, 7, 1, 4, 1, 3, 3, 1, 7, 1, 8, 9, 9, 13, 2, 9, 3, 5, 9, 3, 4, 1, 3, 3, 1, 15, 10, 6, 9, 2, 1, 2, 2, 1, 4, 9, 2, 1, 2, 2, 1, 4, 9, 2, 1, 2, 2, 1, 16, 13, 3, 13, 1, 9, 9, 1, 9, 10, 13, 1, 9, 9, 1, 9, 8, 7, 10, 3, 12, 1, 4, 1, 3, 3, 1, 7, 1, 4, 1, 3, 3, 1, 7, 1, 4, 1, 3, 3, 1, 7, 7, 10, 6, 9, 2, 1, 2, 2, 1, 16, 13, 3, 13, 1, 9, 9, 1, 9, 8, 7, 2, 1, 4, 8, 7, 1, 4, 7, 1, 4, 3, 7, 17, 19, 17, 18, 17] (by decide))
    (by decide +kernel)

end CFSG.LeanEval.Ore.HNW
