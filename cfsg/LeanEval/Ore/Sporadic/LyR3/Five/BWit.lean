module

public import LeanEval.Ore.Sporadic.LyR3.Kit
public import LeanEval.Ore.Sporadic.LyR3.Five.BData
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Ly 5B: commutator witnesses

Kernel-checked: each element `y' k0^j` (class 5B of `Ly`, ATLAS of Finite Groups) equals `[witA, witB]` evaluated in `J`.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.Kit

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

/-- commutator word -/
@[expose] def cwW (a b : List Int) : List Int := a ++ b ++ invW a ++ invW b

/-- `n`-fold repetition of a word -/
@[expose] def rep (w : List Int) (n : ℕ) : List Int := (List.replicate n w).flatten

theorem wit_1_0 : Nat.beq (pk (cwW witA_1_0 witB_1_0)) (pk (rep ypW 1 ++ rep k0W 0)) = true := by
  quickRfl

theorem wit_1_1 : Nat.beq (pk (cwW witA_1_1 witB_1_1)) (pk (rep ypW 1 ++ rep k0W 1)) = true := by
  quickRfl

theorem wit_1_2 : Nat.beq (pk (cwW witA_1_2 witB_1_2)) (pk (rep ypW 1 ++ rep k0W 2)) = true := by
  quickRfl

theorem wit_2_0 : Nat.beq (pk (cwW witA_2_0 witB_2_0)) (pk (rep ypW 2 ++ rep k0W 0)) = true := by
  quickRfl

theorem wit_2_1 : Nat.beq (pk (cwW witA_2_1 witB_2_1)) (pk (rep ypW 2 ++ rep k0W 1)) = true := by
  quickRfl

theorem wit_2_2 : Nat.beq (pk (cwW witA_2_2 witB_2_2)) (pk (rep ypW 2 ++ rep k0W 2)) = true := by
  quickRfl

theorem wit_3_0 : Nat.beq (pk (cwW witA_3_0 witB_3_0)) (pk (rep ypW 3 ++ rep k0W 0)) = true := by
  quickRfl

theorem wit_3_1 : Nat.beq (pk (cwW witA_3_1 witB_3_1)) (pk (rep ypW 3 ++ rep k0W 1)) = true := by
  quickRfl

theorem wit_3_2 : Nat.beq (pk (cwW witA_3_2 witB_3_2)) (pk (rep ypW 3 ++ rep k0W 2)) = true := by
  quickRfl

theorem wit_4_0 : Nat.beq (pk (cwW witA_4_0 witB_4_0)) (pk (rep ypW 4 ++ rep k0W 0)) = true := by
  quickRfl

theorem wit_4_1 : Nat.beq (pk (cwW witA_4_1 witB_4_1)) (pk (rep ypW 4 ++ rep k0W 1)) = true := by
  quickRfl

theorem wit_4_2 : Nat.beq (pk (cwW witA_4_2 witB_4_2)) (pk (rep ypW 4 ++ rep k0W 2)) = true := by
  quickRfl

end CFSG.LeanEval.Ore.LyR3.Kit
