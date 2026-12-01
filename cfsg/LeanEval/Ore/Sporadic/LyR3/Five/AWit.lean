module

public import LeanEval.Ore.Sporadic.LyR3.Five.AData
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Ly 5A: commutator witnesses `x^i p1^a p2^b = [a, b]`

Kernel-checked words exhibiting each element `x^i p1^a p2^b` (`i = 1..4`) as a commutator in `J` (Ore route: explicit commutator certificate; ATLAS of Finite Groups).
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.AB

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

/-- target word `x^i p1^a p2^b` -/
@[expose] def tgt (i a b : ℕ) : List Int := repW [1] (5 * i) ++ repW wp1 a ++ repW wp2 b

theorem wit_1_0_1 : Nat.beq (evP (cwW wA_1_0_1 wB_1_0_1)) (evP (tgt 1 0 1)) = true := by
  quickRfl

theorem wit_2_0_1 : Nat.beq (evP (cwW wA_2_0_1 wB_2_0_1)) (evP (tgt 2 0 1)) = true := by
  quickRfl

theorem wit_3_0_1 : Nat.beq (evP (cwW wA_3_0_1 wB_3_0_1)) (evP (tgt 3 0 1)) = true := by
  quickRfl

theorem wit_4_0_1 : Nat.beq (evP (cwW wA_4_0_1 wB_4_0_1)) (evP (tgt 4 0 1)) = true := by
  quickRfl

theorem wit_1_0_2 : Nat.beq (evP (cwW wA_1_0_2 wB_1_0_2)) (evP (tgt 1 0 2)) = true := by
  quickRfl

theorem wit_2_0_2 : Nat.beq (evP (cwW wA_2_0_2 wB_2_0_2)) (evP (tgt 2 0 2)) = true := by
  quickRfl

theorem wit_3_0_2 : Nat.beq (evP (cwW wA_3_0_2 wB_3_0_2)) (evP (tgt 3 0 2)) = true := by
  quickRfl

theorem wit_4_0_2 : Nat.beq (evP (cwW wA_4_0_2 wB_4_0_2)) (evP (tgt 4 0 2)) = true := by
  quickRfl

theorem wit_1_1_0 : Nat.beq (evP (cwW wA_1_1_0 wB_1_1_0)) (evP (tgt 1 1 0)) = true := by
  quickRfl

theorem wit_2_1_0 : Nat.beq (evP (cwW wA_2_1_0 wB_2_1_0)) (evP (tgt 2 1 0)) = true := by
  quickRfl

theorem wit_3_1_0 : Nat.beq (evP (cwW wA_3_1_0 wB_3_1_0)) (evP (tgt 3 1 0)) = true := by
  quickRfl

theorem wit_4_1_0 : Nat.beq (evP (cwW wA_4_1_0 wB_4_1_0)) (evP (tgt 4 1 0)) = true := by
  quickRfl

theorem wit_1_1_1 : Nat.beq (evP (cwW wA_1_1_1 wB_1_1_1)) (evP (tgt 1 1 1)) = true := by
  quickRfl

theorem wit_2_1_1 : Nat.beq (evP (cwW wA_2_1_1 wB_2_1_1)) (evP (tgt 2 1 1)) = true := by
  quickRfl

theorem wit_3_1_1 : Nat.beq (evP (cwW wA_3_1_1 wB_3_1_1)) (evP (tgt 3 1 1)) = true := by
  quickRfl

theorem wit_4_1_1 : Nat.beq (evP (cwW wA_4_1_1 wB_4_1_1)) (evP (tgt 4 1 1)) = true := by
  quickRfl

theorem wit_1_1_2 : Nat.beq (evP (cwW wA_1_1_2 wB_1_1_2)) (evP (tgt 1 1 2)) = true := by
  quickRfl

theorem wit_2_1_2 : Nat.beq (evP (cwW wA_2_1_2 wB_2_1_2)) (evP (tgt 2 1 2)) = true := by
  quickRfl

theorem wit_3_1_2 : Nat.beq (evP (cwW wA_3_1_2 wB_3_1_2)) (evP (tgt 3 1 2)) = true := by
  quickRfl

theorem wit_4_1_2 : Nat.beq (evP (cwW wA_4_1_2 wB_4_1_2)) (evP (tgt 4 1 2)) = true := by
  quickRfl

theorem wit_1_2_0 : Nat.beq (evP (cwW wA_1_2_0 wB_1_2_0)) (evP (tgt 1 2 0)) = true := by
  quickRfl

theorem wit_2_2_0 : Nat.beq (evP (cwW wA_2_2_0 wB_2_2_0)) (evP (tgt 2 2 0)) = true := by
  quickRfl

theorem wit_3_2_0 : Nat.beq (evP (cwW wA_3_2_0 wB_3_2_0)) (evP (tgt 3 2 0)) = true := by
  quickRfl

theorem wit_4_2_0 : Nat.beq (evP (cwW wA_4_2_0 wB_4_2_0)) (evP (tgt 4 2 0)) = true := by
  quickRfl

theorem wit_1_2_1 : Nat.beq (evP (cwW wA_1_2_1 wB_1_2_1)) (evP (tgt 1 2 1)) = true := by
  quickRfl

theorem wit_2_2_1 : Nat.beq (evP (cwW wA_2_2_1 wB_2_2_1)) (evP (tgt 2 2 1)) = true := by
  quickRfl

theorem wit_3_2_1 : Nat.beq (evP (cwW wA_3_2_1 wB_3_2_1)) (evP (tgt 3 2 1)) = true := by
  quickRfl

theorem wit_4_2_1 : Nat.beq (evP (cwW wA_4_2_1 wB_4_2_1)) (evP (tgt 4 2 1)) = true := by
  quickRfl

theorem wit_1_2_2 : Nat.beq (evP (cwW wA_1_2_2 wB_1_2_2)) (evP (tgt 1 2 2)) = true := by
  quickRfl

theorem wit_2_2_2 : Nat.beq (evP (cwW wA_2_2_2 wB_2_2_2)) (evP (tgt 2 2 2)) = true := by
  quickRfl

theorem wit_3_2_2 : Nat.beq (evP (cwW wA_3_2_2 wB_3_2_2)) (evP (tgt 3 2 2)) = true := by
  quickRfl

theorem wit_4_2_2 : Nat.beq (evP (cwW wA_4_2_2 wB_4_2_2)) (evP (tgt 4 2 2)) = true := by
  quickRfl

end CFSG.LeanEval.Ore.LyR3.AB
