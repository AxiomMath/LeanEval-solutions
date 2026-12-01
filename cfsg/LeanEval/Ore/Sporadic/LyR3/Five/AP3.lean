module

public import LeanEval.Ore.Sporadic.LyR3.Five.AData
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Ly 5A: the Sylow-3 subgroup `<p1, p2>` of `C(x)` (kernel facts)

Kernel-checked: `p1`, `p2` commute with `x` and with each other, have order 3, and the nine products `p1^a p2^b` are pairwise distinct (class 5A of `Ly`, ATLAS of Finite Groups).
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.AB

theorem p1_comm_x : Nat.beq (evP (wp1 ++ repW [1] 5)) (evP (repW [1] 5 ++ wp1)) = true := by quickRfl
theorem p2_comm_x : Nat.beq (evP (wp2 ++ repW [1] 5)) (evP (repW [1] 5 ++ wp2)) = true := by quickRfl
theorem p1_cube : Nat.beq (evP (repW wp1 3)) (evP []) = true := by quickRfl
theorem p2_cube : Nat.beq (evP (repW wp2 3)) (evP []) = true := by quickRfl
theorem p12_comm : Nat.beq (evP (wp1 ++ wp2)) (evP (wp2 ++ wp1)) = true := by quickRfl

theorem p_ne_00_01 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 0)) (evP (repW wp1 0 ++ repW wp2 1))) = true := by quickRfl
theorem p_ne_00_02 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 0)) (evP (repW wp1 0 ++ repW wp2 2))) = true := by quickRfl
theorem p_ne_00_10 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 0)) (evP (repW wp1 1 ++ repW wp2 0))) = true := by quickRfl
theorem p_ne_00_11 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 0)) (evP (repW wp1 1 ++ repW wp2 1))) = true := by quickRfl
theorem p_ne_00_12 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 0)) (evP (repW wp1 1 ++ repW wp2 2))) = true := by quickRfl
theorem p_ne_00_20 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 0)) (evP (repW wp1 2 ++ repW wp2 0))) = true := by quickRfl
theorem p_ne_00_21 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 0)) (evP (repW wp1 2 ++ repW wp2 1))) = true := by quickRfl
theorem p_ne_00_22 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 0)) (evP (repW wp1 2 ++ repW wp2 2))) = true := by quickRfl
theorem p_ne_01_02 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 1)) (evP (repW wp1 0 ++ repW wp2 2))) = true := by quickRfl
theorem p_ne_01_10 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 1)) (evP (repW wp1 1 ++ repW wp2 0))) = true := by quickRfl
theorem p_ne_01_11 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 1)) (evP (repW wp1 1 ++ repW wp2 1))) = true := by quickRfl
theorem p_ne_01_12 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 1)) (evP (repW wp1 1 ++ repW wp2 2))) = true := by quickRfl
theorem p_ne_01_20 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 1)) (evP (repW wp1 2 ++ repW wp2 0))) = true := by quickRfl
theorem p_ne_01_21 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 1)) (evP (repW wp1 2 ++ repW wp2 1))) = true := by quickRfl
theorem p_ne_01_22 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 1)) (evP (repW wp1 2 ++ repW wp2 2))) = true := by quickRfl
theorem p_ne_02_10 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 2)) (evP (repW wp1 1 ++ repW wp2 0))) = true := by quickRfl
theorem p_ne_02_11 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 2)) (evP (repW wp1 1 ++ repW wp2 1))) = true := by quickRfl
theorem p_ne_02_12 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 2)) (evP (repW wp1 1 ++ repW wp2 2))) = true := by quickRfl
theorem p_ne_02_20 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 2)) (evP (repW wp1 2 ++ repW wp2 0))) = true := by quickRfl
theorem p_ne_02_21 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 2)) (evP (repW wp1 2 ++ repW wp2 1))) = true := by quickRfl
theorem p_ne_02_22 : Bool.not (Nat.beq (evP (repW wp1 0 ++ repW wp2 2)) (evP (repW wp1 2 ++ repW wp2 2))) = true := by quickRfl
theorem p_ne_10_11 : Bool.not (Nat.beq (evP (repW wp1 1 ++ repW wp2 0)) (evP (repW wp1 1 ++ repW wp2 1))) = true := by quickRfl
theorem p_ne_10_12 : Bool.not (Nat.beq (evP (repW wp1 1 ++ repW wp2 0)) (evP (repW wp1 1 ++ repW wp2 2))) = true := by quickRfl
theorem p_ne_10_20 : Bool.not (Nat.beq (evP (repW wp1 1 ++ repW wp2 0)) (evP (repW wp1 2 ++ repW wp2 0))) = true := by quickRfl
theorem p_ne_10_21 : Bool.not (Nat.beq (evP (repW wp1 1 ++ repW wp2 0)) (evP (repW wp1 2 ++ repW wp2 1))) = true := by quickRfl
theorem p_ne_10_22 : Bool.not (Nat.beq (evP (repW wp1 1 ++ repW wp2 0)) (evP (repW wp1 2 ++ repW wp2 2))) = true := by quickRfl
theorem p_ne_11_12 : Bool.not (Nat.beq (evP (repW wp1 1 ++ repW wp2 1)) (evP (repW wp1 1 ++ repW wp2 2))) = true := by quickRfl
theorem p_ne_11_20 : Bool.not (Nat.beq (evP (repW wp1 1 ++ repW wp2 1)) (evP (repW wp1 2 ++ repW wp2 0))) = true := by quickRfl
theorem p_ne_11_21 : Bool.not (Nat.beq (evP (repW wp1 1 ++ repW wp2 1)) (evP (repW wp1 2 ++ repW wp2 1))) = true := by quickRfl
theorem p_ne_11_22 : Bool.not (Nat.beq (evP (repW wp1 1 ++ repW wp2 1)) (evP (repW wp1 2 ++ repW wp2 2))) = true := by quickRfl
theorem p_ne_12_20 : Bool.not (Nat.beq (evP (repW wp1 1 ++ repW wp2 2)) (evP (repW wp1 2 ++ repW wp2 0))) = true := by quickRfl
theorem p_ne_12_21 : Bool.not (Nat.beq (evP (repW wp1 1 ++ repW wp2 2)) (evP (repW wp1 2 ++ repW wp2 1))) = true := by quickRfl
theorem p_ne_12_22 : Bool.not (Nat.beq (evP (repW wp1 1 ++ repW wp2 2)) (evP (repW wp1 2 ++ repW wp2 2))) = true := by quickRfl
theorem p_ne_20_21 : Bool.not (Nat.beq (evP (repW wp1 2 ++ repW wp2 0)) (evP (repW wp1 2 ++ repW wp2 1))) = true := by quickRfl
theorem p_ne_20_22 : Bool.not (Nat.beq (evP (repW wp1 2 ++ repW wp2 0)) (evP (repW wp1 2 ++ repW wp2 2))) = true := by quickRfl
theorem p_ne_21_22 : Bool.not (Nat.beq (evP (repW wp1 2 ++ repW wp2 1)) (evP (repW wp1 2 ++ repW wp2 2))) = true := by quickRfl

end CFSG.LeanEval.Ore.LyR3.AB
