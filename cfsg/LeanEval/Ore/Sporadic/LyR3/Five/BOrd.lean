module

public import LeanEval.Ore.Sporadic.LyR3.Kit
public import LeanEval.Ore.Sporadic.LyR3.Five.BData
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Ly 5B: order and commutation facts for `k0`, `y'`

Kernel-checked: `k0` has order 3 in `K = G2(5)`, is nontrivial, and commutes with `y'` (class 5B of `Ly`, ATLAS of Finite Groups).
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.Kit

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

theorem k0_pow3 : Nat.beq (pk (List.replicate 3 k0W).flatten) (pk []) = true := by quickRfl
theorem k0_ne : Bool.not (Nat.beq (pk k0W) (pk [])) = true := by quickRfl
theorem k0_comm : Nat.beq (pk (k0W ++ ypW)) (pk (ypW ++ k0W)) = true := by quickRfl

end CFSG.LeanEval.Ore.LyR3.Kit
