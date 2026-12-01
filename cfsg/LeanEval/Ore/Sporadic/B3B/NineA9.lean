module

public import LeanEval.Ore.Sporadic.B3B.NineReps

/-!
# 9-layer: the order-9 element `A9` of `S` and the central element `-1 ∈ S`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

@[expose] def A9W : List Nat := [3, 3, 2, 1, 2, 1, 2, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 2, 3, 0, 0, 3, 2, 1, 0, 3, 2, 2, 1, 2, 3, 2, 2, 1, 1]
@[expose] def A9D : Dg := [[0,0,0,0,0,2,0,1],[0,0,0,0,0,2,0,2],[1,0,1,0,1,0,1,0],[2,0,1,0,2,0,1,0],[0,2,0,1,0,0,0,0],[0,2,0,2,0,0,0,0],[2,0,2,0,1,0,1,0],[1,0,2,0,2,0,1,0]]
theorem A9D_eval : evalW idD A9W = A9D := by decide +kernel
@[expose] def A9 : S := wordS A9W
theorem A9_rep : RepS A9D A9 := by rw [← A9D_eval]; exact RepS_word _

@[expose] def negW : List Nat := [1, 0, 3, 3, 3, 2, 3, 2, 2, 2, 1, 1, 0, 1, 0, 0, 0, 3, 2, 1, 0, 3, 0, 3, 3, 2, 2]
@[expose] def negD : Dg := [[2,0,0,0,0,0,0,0],[0,2,0,0,0,0,0,0],[0,0,2,0,0,0,0,0],[0,0,0,2,0,0,0,0],[0,0,0,0,2,0,0,0],[0,0,0,0,0,2,0,0],[0,0,0,0,0,0,2,0],[0,0,0,0,0,0,0,2]]
theorem negD_eval : evalW idD negW = negD := by decide +kernel
/-- the central element `-1` of `S` -/
@[expose] def negOne : S := wordS negW

theorem negOne_rep : RepS negD negOne := by rw [← negD_eval]; exact RepS_word _

theorem negOne_val : ((negOne : GL (Fin 8) (ZMod 3)) : Mat8) = -1 := by
  rw [← negOne_rep.2]; show toMat negD = -1
  decide +kernel
end CFSG.LeanEval.Ore.B3B
