module

public import Mathlib

/-!
# GLCore: bit-vector helper

`land_cons_no`: bitwise `&&&` of two numbers whose lowest bits are not both set drops the lowest bit (used by the bit-packed `q = 3` check).
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

theorem land_cons_no (x y m1 m2 : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) (hxy : x = 0 ∨ y = 0) :
    (x + 2 * m1) &&& (y + 2 * m2) = 2 * (m1 &&& m2) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rcases k with _ | k
  · rcases hxy with rfl | rfl <;> simp [Nat.testBit_and, Nat.testBit_zero] <;> omega
  · rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have e1 : (x + 2 * m1) / 2 = m1 := by omega
    have e2 : (y + 2 * m2) / 2 = m2 := by omega
    have e3 : 2 * (m1 &&& m2) / 2 = m1 &&& m2 := by omega
    rw [e1, e2, e3, Nat.testBit_and]

end CFSG.LeanEval.Ore.GLCore
