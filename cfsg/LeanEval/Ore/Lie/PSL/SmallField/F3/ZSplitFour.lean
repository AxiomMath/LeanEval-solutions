module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZDefs
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZSplitFourLo
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZSplitFourHi

/-!
`split_exists3` for `n = 4` (`k = 2`) over `F₃`: the only case not covered by `SplitLarge`
(n ≥ 5).  Split by `rank (A - 1)` into `ZSplitFourLo` / `ZSplitFourHi` (sorried; parallel workers, class tables as fallback).  Same conclusion as `split_exists3_large`.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix CFSG.LeanEval.Ore.F2

theorem split_exists3_four {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 3)
    (A : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K) (hA : GoodZ A)
    (c0 r0 : Fin (2 + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ (T Ti : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K) (r c : Fin (2 + 1) → K)
      (D' : Matrix (Fin (2 + 1)) (Fin (2 + 1)) K),
      T * Ti = 1 ∧ Ti * T = 1 ∧ T * A * Ti = rblk 1 r c (D' + vecMulVec c r) ∧
      (T *ᵥ c0) 0 = 1 ∧ (r0 ᵥ* Ti) 0 = 1 ∧ c ≠ 0 ∧ r ≠ 0 ∧ GoodZ D' := by
  by_cases h3 : 3 ≤ (A - 1).rank
  · exact split_exists3_four_hi hK A hA c0 r0 hc hr h3
  · exact split_exists3_four_lo hK A hA c0 r0 hc hr (by omega)

end CFSG.LeanEval.Ore.F3
