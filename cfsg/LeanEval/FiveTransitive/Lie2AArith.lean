module

public import Mathlib.Tactic.Linarith

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

/-- Closing arithmetic for `psu_no_four_transitive`: with `X = Q^r ≤ n = y + 3`, `n ≥ 81`,
`(y+1) y ≤ c` and `c (Q+1) ≤ (Q X + 1)(X + 1)` we get a contradiction. -/
theorem psu_arith (Q r y c X : ℕ) (hQ : 2 ≤ Q) (hr : 2 ≤ r) (hX : X = Q ^ r) (hy78 : 78 ≤ y)
    (hyX : X ≤ y + 3) (hc : (y + 1) * y ≤ c) (hcc : c * (Q + 1) ≤ (Q * X + 1) * (X + 1)) :
    False := by
  have hXQ : Q * Q ≤ X := by
    rw [hX, ← pow_two]; exact Nat.pow_le_pow_right (by omega) hr
  have hmain : (y + 1) * y * (Q + 1) ≤ (Q * X + 1) * (X + 1) :=
    le_trans (Nat.mul_le_mul_right _ hc) hcc
  by_cases hA : 6 * (Q + 1) ≤ X
  · obtain ⟨z, hz⟩ : ∃ z, X = z + 3 := ⟨X - 3, by omega⟩
    have hzy : z ≤ y := by omega
    have hz6 : 6 * Q + 3 ≤ z := by omega
    have h1 : (z + 1) * z * (Q + 1) ≤ (y + 1) * y * (Q + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hzy)
    rw [hz] at hmain
    nlinarith [Nat.mul_le_mul hz6 hz6, Nat.mul_le_mul_left z hz6]
  · push Not at hA
    have hQ6 : Q ≤ 6 := by nlinarith
    have hX41 : X ≤ 41 := by omega
    have h1 : 79 * 78 ≤ (y + 1) * y := Nat.mul_le_mul (by omega) hy78
    have h2 : (Q * X + 1) * (X + 1) ≤ (6 * 41 + 1) * (41 + 1) :=
      Nat.mul_le_mul (by nlinarith [Nat.mul_le_mul hQ6 hX41]) (by omega)
    have h3 : 79 * 78 * 3 ≤ (y + 1) * y * (Q + 1) :=
      Nat.mul_le_mul h1 (by omega)
    omega

end CFSG.Applications.LeanEval.FiveTransitive
