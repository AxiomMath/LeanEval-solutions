module

public import Certificates.Kernel.J4Count.FiveM24

/-!
# `M24`: the centraliser of a `7A` element has order at most `42`

Data for `ξ = τ₁ τ₂⁻¹` (cycle type `1³ 7³`): the table `z7` of `ξ`, the base `[0,3,17,1,2,4]` (the three fixed
points, then one point in each `7`-cycle), the decomposition of every point as `ξ^k(b_i)`, and the finite
filter `goodL` of candidate image lists of the base (as a function: `ξ^k(b_i) ↦ ξ^k(L_i)`) that are
bijections preserving the Golay code.  `card_good : goodL.length ≤ 42` is a kernel computation.
-/

public section

namespace CFSG.LeanEval.Ore.J4Loc

open CFSG.KC.J4Five CFSG.KC.J4Count CFSG.KC.J4Q

@[expose] def z7 : List Nat :=
  [0, 19, 22, 3, 5, 21, 12, 18, 11, 14, 20, 9, 23, 2, 13, 7, 4, 17, 10, 15, 1, 6, 8, 16]
@[expose] def base7 : List Nat := [0, 3, 17, 1, 2, 4]
@[expose] def decI : List Nat :=
  [0, 3, 4, 1, 5, 5, 5, 3, 4, 4, 3, 4, 5, 4, 4, 3, 5, 2, 3, 3, 3, 5, 4, 5]
@[expose] def decK : List Nat :=
  [0, 0, 0, 0, 0, 1, 3, 3, 2, 4, 5, 3, 4, 6, 5, 2, 6, 0, 4, 1, 6, 2, 1, 5]
@[expose] noncomputable def bldL (L : List Nat) (y : Nat) : Nat :=
  zPow z7 (getN 0 decK y) (getN 0 L (getN 0 decI y))
@[expose] def permsF : List (List Nat) :=
  [[0, 3, 17], [0, 17, 3], [3, 0, 17], [3, 17, 0], [17, 0, 3], [17, 3, 0]]
@[expose] def Nn : List Nat := [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23]
@[expose] def candL : List (List Nat) :=
  permsF.flatMap fun a => Nn.flatMap fun x => Nn.flatMap fun y => Nn.map fun z => a ++ [x, y, z]
@[expose] noncomputable def okL (L : List Nat) : Bool :=
  genOK GB GP (bldL L) && decide (((List.range 24).map (bldL L)).Nodup)
@[expose] noncomputable def goodL : List (List Nat) := candL.filter okL

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem card_good : goodL.length ≤ 42 := by decide +kernel

end CFSG.LeanEval.Ore.J4Loc
