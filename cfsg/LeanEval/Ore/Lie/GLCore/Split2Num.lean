module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-!
# split_two: numeric inequalities for regime A
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

theorem num_x1_small (k a ρ : ℕ) (hρ2 : 2 ≤ ρ) (hρ4 : ρ ≤ 4) (ha : a + 2 ≤ ρ) (hN : 7 ≤ k + ρ) :
    2 ^ (k + a - 1) + 2 ^ (ρ + 2 - 1) + 2 ^ k < 2 ^ (k + ρ - 1) := by
  have hk : 3 ≤ k := by omega
  interval_cases ρ
  · have ha0 : a = 0 := by omega
    subst ha0
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    have e1 : 2 ^ (j + 5 + 0 - 1) = 2 ^ j * 16 := by
      rw [show j + 5 + 0 - 1 = j + 4 by omega, pow_add]; norm_num
    have e2 : 2 ^ (2 + 2 - 1) = 8 := by norm_num
    have e3 : 2 ^ (j + 5) = 2 ^ j * 32 := by rw [pow_add]; norm_num
    have e4 : 2 ^ (j + 5 + 2 - 1) = 2 ^ j * 64 := by
      rw [show j + 5 + 2 - 1 = j + 6 by omega, pow_add]; norm_num
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  · have ha1 : a ≤ 1 := by omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    have e1 : 2 ^ (j + 4 + a - 1) ≤ 2 ^ (j + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ (j + 4) = 2 ^ j * 16 := by rw [pow_add]; norm_num
    have e2 : 2 ^ (3 + 2 - 1) = 16 := by norm_num
    have e4 : 2 ^ (j + 4 + 3 - 1) = 2 ^ j * 64 := by
      rw [show j + 4 + 3 - 1 = j + 6 by omega, pow_add]; norm_num
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  · have ha2 : a ≤ 2 := by omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have e1 : 2 ^ (j + 3 + a - 1) ≤ 2 ^ (j + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ (j + 3) = 2 ^ j * 8 := by rw [pow_add]; norm_num
    have e5 : 2 ^ (j + 4) = 2 ^ j * 16 := by rw [pow_add]; norm_num
    have e2 : 2 ^ (4 + 2 - 1) = 32 := by norm_num
    have e4 : 2 ^ (j + 3 + 4 - 1) = 2 ^ j * 64 := by
      rw [show j + 3 + 4 - 1 = j + 6 by omega, pow_add]; norm_num
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega

theorem num_x1_big (k a ρ : ℕ) (hρ5 : 5 ≤ ρ) (ha : a ≤ 2) (hk : 2 ≤ k) :
    2 ^ (k + a - 1) + 2 ^ (0 - 1) + 2 ^ k < 2 ^ (k + ρ - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e1 : 2 ^ (j + 2 + a - 1) ≤ 2 ^ (j + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ (j + 3) = 2 ^ j * 8 := by rw [pow_add]; norm_num
  have e3 : 2 ^ (j + 2) = 2 ^ j * 4 := by rw [pow_add]; norm_num
  have e4 : 2 ^ (j + 2 + 5 - 1) ≤ 2 ^ (j + 2 + ρ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e5 : 2 ^ (j + 2 + 5 - 1) = 2 ^ j * 64 := by
    rw [show j + 2 + 5 - 1 = j + 6 by omega, pow_add]; norm_num
  have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  simp only [Nat.zero_sub, pow_zero] at *
  omega

theorem num_U (n p : ℕ) (hn : 4 ≤ n) (hp : p ≤ 8) :
    2 * (2 ^ 4 + 2 ^ (3 + n - 2) + 2 ^ 1 + p) < 2 ^ (3 + n) := by
  have hp1 : 2 ^ (3 + n - 2) * 2 = 2 ^ (3 + n - 1) := by rw [← pow_succ]; congr 1; omega
  have hp2 : 2 ^ (3 + n - 1) * 2 = 2 ^ (3 + n) := by rw [← pow_succ]; congr 1; omega
  have hp3 : 2 ^ 6 ≤ 2 ^ (3 + n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at *
  omega

end CFSG.LeanEval.Ore.GLCore
