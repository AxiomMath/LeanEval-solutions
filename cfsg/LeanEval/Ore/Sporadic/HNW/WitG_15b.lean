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
@[expose] def strG_15b (s : String) : List Int := s.toList.map HNData.letterOf

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- class `15b`: `r = [x, y]` with `|x| = 27` letters and `y` of 2766 letters (351 chunks) -/
theorem hnwG_15b : evalWord CFSG.LeanEval.Ore.HNData.abg [-2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1] ∈ commutatorSet JH :=
  comm_of_check (PR_PW PR_Gab PR_GabI [-2, 1, -2, 1, 2, 1, 2, 1, 2, 1, 2, 1])
    (PR_PW PR_Gab PR_GabI (strG_15b "abababaBaBaBaBabaBaBaBabaBa")) (PR_PWc [19, 3, 9, 9, 2, 8, 15, 4, 4, 7, 15, 16, 10, 16, 13, 9, 10, 16, 8, 15, 4, 4, 7, 15, 16, 8, 6, 1, 13, 13, 15, 12, 3, 1, 7, 11, 6, 2, 1, 4, 12, 12, 9, 8, 8, 13, 10, 9, 6, 10, 6, 15, 6, 2, 1, 4, 12, 4, 16, 10, 2, 4, 16, 16, 13, 8, 7, 13, 13, 8, 6, 7, 10, 3, 12, 13, 12, 3, 1, 7, 7, 11, 13, 3, 6, 7, 10, 8, 6, 1, 13, 13, 13, 13, 8, 9, 11, 14, 13, 16, 4, 16, 10, 2, 4, 16, 3, 16, 10, 2, 4, 16, 6, 10, 6, 11, 13, 11, 16, 11, 1, 9, 10, 14, 8, 6, 1, 13, 13, 15, 12, 3, 1, 7, 11, 6, 2, 1, 4, 4, 5, 16, 8, 10, 16, 5, 16, 11, 1, 9, 10, 7, 6, 1, 13, 13, 13, 10, 16, 16, 14, 4, 14, 5, 5, 10, 6, 8, 15, 4, 4, 7, 15, 16, 10, 16, 13, 9, 10, 16, 11, 13, 11, 4, 16, 10, 2, 4, 16, 6, 10, 6, 15, 6, 2, 1, 4, 4, 6, 7, 10, 3, 12, 5, 10, 6, 11, 13, 3, 16, 11, 1, 9, 10, 14, 8, 6, 1, 13, 13, 15, 12, 3, 1, 7, 11, 6, 2, 1, 4, 14, 11, 1, 9, 10, 12, 15, 16, 3, 16, 10, 15, 6, 2, 1, 4, 14, 11, 1, 9, 10, 10, 10, 16, 1, 6, 12, 10, 16, 8, 15, 4, 4, 7, 15, 6, 15, 4, 4, 7, 15, 12, 3, 12, 5, 10, 6, 16, 6, 2, 1, 4, 12, 16, 11, 1, 9, 10, 14, 8, 6, 1, 13, 5, 12, 3, 1, 7, 7, 8, 15, 4, 5, 14, 7, 15, 16, 10, 16, 13, 9, 10, 8, 10, 16, 13, 9, 10, 16, 11, 13, 3, 6, 7, 14, 8, 6, 1, 13, 13, 15, 12, 3, 1, 7, 7, 16, 6, 2, 1, 4, 14, 11, 1, 9, 10, 17, 18, 17, 19, 17] (by decide))
    (by decide +kernel)

end CFSG.LeanEval.Ore.HNW
