module

public import LeanEval.Ore.Sporadic.MLoc.Good3AData.C2BLemma

/-!
# Good3A C2B data, part 3: class 71 (the other classes 83–107 of this part are UNROOTED: `Good3A/Unrooted`)

Each `c2b_i` gives a word `c` with `c · rep 2 · c⁻¹` commuting with `rep i`, checked on the 6 base
points with `Fi24D.eq_of_ev`.
-/

public section

namespace CFSG.LeanEval.Ore.M.Good3AData

open CFSG.LeanEval.Ore.Fi24D

/-- C2B witness for class 71 -/
theorem c2b_71 : C2BAt 71 :=
  c2bAt_of_chk (cw := [25, 25, 7, 19, 1, 7, 0, 5, 7, 5, 7, 5, 7, 5, 5, 7, 7, 7, 5, 7, 5, 5, 7, 5, 7, 7, 7, 5, 9, 11, 11, 9, 11, 9, 11, 9, 11, 9, 11, 13, 15, 15, 15, 15, 13, 13, 13, 15, 13, 15, 15, 15, 15, 13, 15, 12, 17, 12, 20, 25]) (by quickRfl)

end CFSG.LeanEval.Ore.M.Good3AData
