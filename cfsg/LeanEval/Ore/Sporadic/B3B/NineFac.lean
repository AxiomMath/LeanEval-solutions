module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

public section

namespace CFSG.LeanEval.Ore.B3B

theorem factorization_pow_mul (p : ℕ) (hp : p.Prime) (a b : ℕ) (hb : ¬ p ∣ b) (hb0 : b ≠ 0) :
    (p ^ a * b).factorization p = a := by
  rw [Nat.factorization_mul (by exact (pow_pos hp.pos a).ne') hb0, Nat.Prime.factorization_pow hp]
  simp [Nat.factorization_eq_zero_of_not_dvd hb]

theorem fac3_S : (3317760 : ℕ).factorization 3 = 4 := by
  have h : (3317760 : ℕ) = 3 ^ 4 * 40960 := by norm_num
  rw [h]; exact factorization_pow_mul 3 Nat.prime_three 4 40960 (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore.B3B
