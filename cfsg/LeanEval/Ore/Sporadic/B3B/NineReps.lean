module

public import LeanEval.Ore.Sporadic.B3B.NineS

/-!
# 9-layer: representatives `s_0 … s_3` of the four classes of elements of order 3 of `S`
(`s_1 = s_0⁻¹`), as words in the generators, with their digit lists.
-/

public section

namespace CFSG.LeanEval.Ore.B3B

@[expose] def repW0 : List Nat := [3, 3, 2, 1, 2, 1, 2, 1, 0, 1, 2, 3, 0, 3, 2, 3, 3, 2, 1, 0, 0, 3, 2, 2, 1]
@[expose] def repD0 : Dg := [[0, 1, 2, 0, 2, 1, 2, 1], [2, 1, 1, 2, 1, 0, 0, 1], [2, 2, 2, 2, 1, 0, 0, 1], [0, 1, 2, 0, 1, 1, 2, 2], [1, 0, 0, 2, 1, 1, 2, 2], [2, 2, 2, 2, 0, 1, 1, 0], [2, 1, 1, 2, 0, 2, 2, 0], [2, 0, 0, 1, 2, 1, 2, 1]]
theorem repD0_eval : evalW idD repW0 = repD0 := by decide +kernel
@[expose] def rep0 : S := wordS repW0
theorem rep0_rep : RepS repD0 rep0 := by rw [← repD0_eval]; exact RepS_word _

@[expose] def repW1 : List Nat := [3, 0, 0, 1, 2, 2, 3, 0, 1, 1, 0, 1, 2, 1, 0, 3, 2, 3, 0, 3, 0, 3, 0, 1, 1]
@[expose] def repD1 : Dg := [[1, 0, 0, 2, 1, 2, 2, 2], [1, 1, 2, 1, 2, 0, 0, 2], [2, 1, 2, 2, 1, 0, 0, 1], [2, 0, 0, 1, 2, 2, 2, 1], [2, 1, 1, 1, 0, 2, 2, 0], [0, 1, 2, 0, 1, 1, 2, 1], [0, 1, 2, 0, 2, 1, 2, 2], [1, 1, 1, 2, 0, 2, 2, 0]]
theorem repD1_eval : evalW idD repW1 = repD1 := by decide +kernel
@[expose] def rep1 : S := wordS repW1
theorem rep1_rep : RepS repD1 rep1 := by rw [← repD1_eval]; exact RepS_word _

@[expose] def repW2 : List Nat := [1, 0, 3, 3, 3, 2, 3, 2, 2, 3, 0, 0, 1, 2, 3, 0, 1, 2, 3, 2, 3, 2, 3, 2, 1]
@[expose] def repD2 : Dg := [[0, 0, 0, 2, 1, 0, 0, 2], [0, 2, 0, 0, 0, 2, 1, 0], [0, 1, 0, 0, 0, 1, 1, 0], [0, 0, 0, 2, 2, 0, 0, 2], [1, 0, 0, 2, 2, 0, 0, 0], [0, 2, 1, 0, 0, 0, 2, 0], [0, 1, 1, 0, 0, 0, 2, 0], [2, 0, 0, 2, 1, 0, 0, 0]]
theorem repD2_eval : evalW idD repW2 = repD2 := by decide +kernel
@[expose] def rep2 : S := wordS repW2
theorem rep2_rep : RepS repD2 rep2 := by rw [← repD2_eval]; exact RepS_word _

@[expose] def repW3 : List Nat := [1, 0, 3, 3, 3, 2, 3, 2, 2, 2, 2, 2, 1, 0, 1, 1, 0, 1, 0, 3, 0, 3, 2, 2, 3, 2, 3, 2]
@[expose] def repD3 : Dg := [[0, 1, 2, 2, 2, 0, 2, 1], [1, 2, 1, 0, 2, 2, 0, 1], [1, 0, 1, 1, 0, 2, 2, 1], [1, 2, 0, 1, 1, 1, 1, 0], [1, 1, 1, 0, 2, 1, 0, 2], [0, 1, 1, 2, 1, 0, 1, 1], [1, 1, 0, 2, 1, 2, 1, 0], [2, 0, 2, 1, 0, 2, 1, 1]]
theorem repD3_eval : evalW idD repW3 = repD3 := by decide +kernel
@[expose] def rep3 : S := wordS repW3
theorem rep3_rep : RepS repD3 rep3 := by rw [← repD3_eval]; exact RepS_word _

end CFSG.LeanEval.Ore.B3B
