module

public import LeanEval.Ore.Lie.GLCore.Split3Bridge
public import LeanEval.Ore.Lie.GLCore.Split3Five

/-!
# `split_three` (q = 3, d = 2): final combination

`n = 3` (N = 5) from `split_three_five`, `n ≥ 4` (N ≥ 6) from `split_three_large`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

theorem split_three [Finite K] (hK : Nat.card K = 3) (n : ℕ) (hn : 3 ≤ n)
    (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (hdet : A.det = 1) (hA : Good3 A) (h1 : A ≠ 1)
    (c0 r0 : Fin (2 + n) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    SplitData 2 A c0 r0 Good3 := by
  by_cases h3 : n = 3
  · subst h3
    exact split_three_five hK A hdet hA h1 c0 r0 hc hr
  · exact split_three_large hK n (by omega) A hdet hA h1 c0 r0 hc hr

end CFSG.LeanEval.Ore.GLCore
