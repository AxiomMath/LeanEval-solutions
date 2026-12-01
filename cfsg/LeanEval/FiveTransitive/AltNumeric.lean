module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

theorem descFactorial_four_eq (x : ℕ) :
    (x + 3).descFactorial 4 = (x + 3) * (x + 2) * (x + 1) * x := by
  simp [Nat.descFactorial_succ]
  ring

/-- `n ≥ 81` and `2 · n(n-1)(n-2)(n-3) ≤ m!` force `m ≥ 12`. -/
theorem alt_twelve_le (m n : ℕ) (hn : 81 ≤ n) (h : 2 * n.descFactorial 4 ≤ m.factorial) :
    12 ≤ m := by
  by_contra hm
  have h1 : m.factorial ≤ (11 : ℕ).factorial := Nat.factorial_le (by omega)
  obtain ⟨x, rfl⟩ : ∃ x, n = x + 3 := ⟨n - 3, by omega⟩
  rw [descFactorial_four_eq] at h
  have h11 : (11 : ℕ).factorial = 39916800 := by decide
  have : 78 ≤ x := by omega
  have h2 : 81 * 80 * 79 * 78 ≤ (x + 3) * (x + 2) * (x + 1) * x := by
    have a : 81 ≤ x + 3 := by omega
    have b : 80 ≤ x + 2 := by omega
    have c : 79 ≤ x + 1 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a b) c) this
  omega

theorem fact_pow_four_lt (q : ℕ) (hq : 6 ≤ q) :
    128 * (2 * q).factorial < (q.factorial) ^ 4 := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    have e1 : (2 * (q + 1)).factorial = (2 * q + 2) * (2 * q + 1) * (2 * q).factorial := by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have e2 : ((q + 1).factorial) ^ 4 = (q + 1) ^ 4 * (q.factorial) ^ 4 := by
      rw [Nat.factorial_succ]; ring
    rw [e1, e2]
    have h3 : (2 * q + 2) * (2 * q + 1) ≤ (q + 1) ^ 4 := by
      have h6 : 6 ≤ q := hq
      nlinarith [Nat.mul_le_mul h6 h6, Nat.mul_le_mul (Nat.mul_le_mul h6 h6) h6]
    have h4 : (2 * q + 2) * (2 * q + 1) * (128 * (2 * q).factorial)
        ≤ (q + 1) ^ 4 * (128 * (2 * q).factorial) := Nat.mul_le_mul_right _ h3
    have h5 : (q + 1) ^ 4 * (128 * (2 * q).factorial) < (q + 1) ^ 4 * (q.factorial) ^ 4 :=
      Nat.mul_lt_mul_of_pos_left ih (by positivity)
    have h7 : 128 * ((2 * q + 2) * (2 * q + 1) * (2 * q).factorial)
        = (2 * q + 2) * (2 * q + 1) * (128 * (2 * q).factorial) := by ring
    omega

/-- Bochert-type numerics. -/
theorem alt_bochert_false (m n : ℕ) (hm : 12 ≤ m) (hn : 81 ≤ n)
    (hB : ((m + 1) / 2).factorial ≤ 2 * n) (h : 2 * n.descFactorial 4 ≤ m.factorial) :
    False := by
  set q := (m + 1) / 2 with hq
  have hq6 : 6 ≤ q := by omega
  have hmq : m ≤ 2 * q := by omega
  have h1 : m.factorial ≤ (2 * q).factorial := Nat.factorial_le hmq
  have h2 := fact_pow_four_lt q hq6
  have hq12 : 720 ≤ q.factorial := by
    have : (6 : ℕ).factorial ≤ q.factorial := Nat.factorial_le hq6
    simpa [Nat.factorial] using this
  obtain ⟨x, rfl⟩ : ∃ x, n = x + 3 := ⟨n - 3, by omega⟩
  rw [descFactorial_four_eq] at h
  have hx : q.factorial ≤ 4 * x := by omega
  have h4 : x ^ 4 ≤ (x + 3) * (x + 2) * (x + 1) * x := by
    have : x * x * x * x ≤ (x + 3) * (x + 2) * (x + 1) * x :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) le_rfl
    nlinarith [this]
  have h5 : (q.factorial) ^ 4 ≤ (4 * x) ^ 4 := Nat.pow_le_pow_left hx 4
  have h6 : (4 * x) ^ 4 = 256 * x ^ 4 := by ring
  omega

end CFSG.Applications.LeanEval.FiveTransitive
