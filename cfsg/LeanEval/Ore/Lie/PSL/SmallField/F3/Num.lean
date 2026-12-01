module

public import Mathlib

public section

namespace CFSG.LeanEval.Ore.F3

/-- the counting inequality for the choice of `l` -/
theorem num_ineq (n ρ σ : ℕ) (hn : 6 ≤ n) (hρ : 2 ≤ ρ) (hσ : 2 ≤ σ) (hρn : ρ ≤ n) (hσn : σ ≤ n)
    (hs : n ≤ ρ + σ) :
    3 ^ (n - ρ - 1) + 3 ^ (n - σ - 1) + (if ρ ≤ 3 then 9 else 0) + (if σ ≤ 3 then 9 else 0) +
      2 * 3 ^ (n - ρ) + 3 ^ (n - σ) + 2 < 3 ^ (n - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
  have hx : 0 < 3 ^ j := by positivity
  have p5 : 3 ^ (j + 6 - 1) = 243 * 3 ^ j := by
    rw [show j + 6 - 1 = j + 5 by omega, pow_add]; norm_num; ring
  have key : ∀ e : ℕ, e ≤ j + 6 → 3 ^ e ≤ 729 * 3 ^ j := by
    intro e he
    calc 3 ^ e ≤ 3 ^ (j + 6) := Nat.pow_le_pow_right (by norm_num) he
      _ = 729 * 3 ^ j := by rw [pow_add]; ring
  -- case analysis on ρ and σ
  rcases (show ρ = 2 ∨ ρ = 3 ∨ 4 ≤ ρ by omega) with rfl | rfl | h4
  · -- ρ = 2, σ ≥ j + 4
    have hb : j + 6 - σ ≤ 2 := by omega
    have b1 : 3 ^ (j + 6 - σ) ≤ 9 := by
      calc 3 ^ (j + 6 - σ) ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) hb
        _ = 9 := by norm_num
    have b2 : 3 ^ (j + 6 - σ - 1) ≤ 3 := by
      calc 3 ^ (j + 6 - σ - 1) ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 3 := by norm_num
    have a1 : 3 ^ (j + 6 - 2 - 1) = 27 * 3 ^ j := by
      rw [show j + 6 - 2 - 1 = j + 3 by omega, pow_add]; norm_num; ring
    have a2 : 3 ^ (j + 6 - 2) = 81 * 3 ^ j := by
      rw [show j + 6 - 2 = j + 4 by omega, pow_add]; norm_num; ring
    have hσ4 : ¬ σ ≤ 3 := by omega
    simp only [le_refl, show (2:ℕ) ≤ 3 by norm_num, if_true, hσ4, if_false]
    rw [a1, a2, p5]
    have : 27 ≤ 27 * 3 ^ j := by nlinarith
    omega
  · -- ρ = 3
    have hb : j + 6 - σ ≤ 3 := by omega
    have b1 : 3 ^ (j + 6 - σ) ≤ 27 := by
      calc 3 ^ (j + 6 - σ) ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) hb
        _ = 27 := by norm_num
    have b2 : 3 ^ (j + 6 - σ - 1) ≤ 9 := by
      calc 3 ^ (j + 6 - σ - 1) ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 9 := by norm_num
    have a1 : 3 ^ (j + 6 - 3 - 1) = 9 * 3 ^ j := by
      rw [show j + 6 - 3 - 1 = j + 2 by omega, pow_add]; norm_num; ring
    have a2 : 3 ^ (j + 6 - 3) = 27 * 3 ^ j := by
      rw [show j + 6 - 3 = j + 3 by omega, pow_add]; norm_num; ring
    simp only [show (3:ℕ) ≤ 3 by norm_num, if_true]
    rw [a1, a2, p5]
    by_cases hσ3 : σ ≤ 3
    · simp only [hσ3, if_true]
      have : j = 0 := by omega
      subst this
      have hσ : σ = 3 := by omega
      subst hσ
      norm_num
    · simp only [hσ3, if_false]
      have : 1 ≤ 3 ^ j := hx
      omega
  · -- ρ ≥ 4
    have hρ3 : ¬ ρ ≤ 3 := by omega
    simp only [hρ3, if_false]
    have ha1 : 3 ^ (j + 6 - ρ - 1) ≤ 3 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have ha2 : 3 ^ (j + 6 - ρ) ≤ 3 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e1 : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ]; ring
    have e2 : 3 ^ (j + 2) = 9 * 3 ^ j := by rw [pow_add]; norm_num; ring
    rcases (show σ = 2 ∨ σ = 3 ∨ 4 ≤ σ by omega) with rfl | rfl | h4'
    · have hρ' : j + 4 ≤ ρ := by omega
      have c1 : 3 ^ (j + 6 - ρ - 1) ≤ 3 := by
        calc 3 ^ (j + 6 - ρ - 1) ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 3 := by norm_num
      have c2 : 3 ^ (j + 6 - ρ) ≤ 9 := by
        calc 3 ^ (j + 6 - ρ) ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 9 := by norm_num
      have d1 : 3 ^ (j + 6 - 2 - 1) = 27 * 3 ^ j := by
        rw [show j + 6 - 2 - 1 = j + 3 by omega, pow_add]; norm_num; ring
      have d2 : 3 ^ (j + 6 - 2) = 81 * 3 ^ j := by
        rw [show j + 6 - 2 = j + 4 by omega, pow_add]; norm_num; ring
      simp only [show (2:ℕ) ≤ 3 by norm_num, if_true]
      rw [d1, d2, p5]
      have : 1 ≤ 3 ^ j := hx
      omega
    · have c1 : 3 ^ (j + 6 - ρ - 1) ≤ 3 * 3 ^ j := by rw [← e1]; exact ha1
      have c2 : 3 ^ (j + 6 - ρ) ≤ 9 * 3 ^ j := by rw [← e2]; exact ha2
      have d1 : 3 ^ (j + 6 - 3 - 1) = 9 * 3 ^ j := by
        rw [show j + 6 - 3 - 1 = j + 2 by omega, pow_add]; norm_num; ring
      have d2 : 3 ^ (j + 6 - 3) = 27 * 3 ^ j := by
        rw [show j + 6 - 3 = j + 3 by omega, pow_add]; norm_num; ring
      simp only [show (3:ℕ) ≤ 3 by norm_num, if_true]
      rw [d1, d2, p5]
      have : 1 ≤ 3 ^ j := hx
      omega
    · have hσ3 : ¬ σ ≤ 3 := by omega
      simp only [hσ3, if_false]
      have c1 : 3 ^ (j + 6 - ρ - 1) ≤ 3 * 3 ^ j := by rw [← e1]; exact ha1
      have c2 : 3 ^ (j + 6 - ρ) ≤ 9 * 3 ^ j := by rw [← e2]; exact ha2
      have d1 : 3 ^ (j + 6 - σ - 1) ≤ 3 * 3 ^ j := by
        rw [← e1]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have d2 : 3 ^ (j + 6 - σ) ≤ 9 * 3 ^ j := by
        rw [← e2]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ 3 ^ j := hx
      omega

/-- refined counting inequality, valid from `n = 5` -/
theorem num_ineq5 (n ρ σ : ℕ) (hn : 5 ≤ n) (hρ : 2 ≤ ρ) (hσ : 2 ≤ σ) (hρn : ρ ≤ n) (hσn : σ ≤ n)
    (hs : n ≤ ρ + σ) :
    3 ^ (n - ρ - 1) + 3 ^ (n - σ - 1) + (if ρ ≤ 3 then 9 else 0) + (if σ ≤ 3 then 9 else 0) +
      3 ^ (n - ρ) + 3 ^ (n - σ) + 2 < 3 ^ (n - 1) := by
  by_cases h6 : 6 ≤ n
  · have := num_ineq n ρ σ h6 hρ hσ hρn hσn hs
    have h1 : 3 ^ (n - ρ) ≤ 2 * 3 ^ (n - ρ) := by omega
    omega
  · have : n = 5 := by omega
    subst this
    interval_cases ρ <;> interval_cases σ <;> simp_all

theorem num_u5 (n : ℕ) (hn : 5 ≤ n) : 3 ^ (n - 4) + 3 < 3 ^ (n - 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
  have a1 : 3 ^ (j + 5 - 4) = 3 * 3 ^ j := by
    rw [show j + 5 - 4 = j + 1 by omega, pow_add]; norm_num; ring
  have a2 : 3 ^ (j + 5 - 3) = 9 * 3 ^ j := by
    rw [show j + 5 - 3 = j + 2 by omega, pow_add]; norm_num; ring
  have : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
  rw [a1, a2]; omega

end CFSG.LeanEval.Ore.F3
