module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Choose.Basic

public section

/-! Arithmetic for the small symplectic cases: `(X)_4 ∣ |Sp(2n,q)|` with `q^n ≤ X ≤ q^n + 2` is impossible
for `n = 2, 3` (`q = 2^f`, `q^n` large). -/

namespace CFSG.Applications.LeanEval.FiveTransitive.DX

theorem descFactorial_four (X : ℕ) (hX : 4 ≤ X) :
    X.descFactorial 4 = X * (X - 1) * (X - 2) * (X - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, X = k + 4 := ⟨X - 4, by omega⟩
  have e1 : k + 4 - 1 = k + 3 := by omega
  have e2 : k + 4 - 2 = k + 2 := by omega
  have e3 : k + 4 - 3 = k + 1 := by omega
  rw [e1, e2, e3]
  simp [Nat.descFactorial_succ]; ring

theorem le_of_dvd_add {d t c : ℕ} (hc : 0 < c) (h : d ∣ d * t + c) : d ≤ c :=
  Nat.le_of_dvd hc ((Nat.dvd_add_right (dvd_mul_right d t)).mp h)

/-- `n = 2`: `(X)_4 ∣ Q²(Q-1)(Q²-1)` with `Q ≤ X ≤ Q+2` forces `Q ≤ 27`. -/
theorem arith_sp2 (Q X : ℕ) (hQ : 28 ≤ Q) (h1 : Q ≤ X) (h2 : X ≤ Q + 2)
    (hd : X.descFactorial 4 ∣ Q ^ 2 * ((Q - 1) * (Q ^ 2 - 1))) : False := by
  obtain ⟨R, rfl⟩ : ∃ R, Q = R + 3 := ⟨Q - 3, by omega⟩
  have hX : 4 ≤ X := by omega
  rw [descFactorial_four X hX] at hd
  have e1 : R + 3 - 1 = R + 2 := by omega
  have e2 : (R + 3) ^ 2 - 1 = (R + 2) * (R + 4) := by
    have : (R + 3) ^ 2 = (R + 2) * (R + 4) + 1 := by ring
    omega
  rw [e1, e2] at hd
  have hcases : X = R + 3 ∨ X = R + 4 ∨ X = R + 5 := by omega
  rcases hcases with rfl | rfl | rfl
  · have e3 : R + 3 - 1 = R + 2 := by omega
    have e4 : R + 3 - 2 = R + 1 := by omega
    have e5 : R + 3 - 3 = R := by omega
    rw [e3, e4, e5] at hd
    have hd' : (R + 3) * (R + 2) * ((R + 1) * R) ∣ (R + 3) * (R + 2) * ((R + 3) * (R + 2) * (R + 4)) := by
      convert hd using 1 <;> ring
    have hpos : 0 < (R + 3) * (R + 2) := by positivity
    have h3 := Nat.dvd_of_mul_dvd_mul_left hpos hd'
    have h4 : R ∣ R * (R ^ 2 + 9 * R + 26) + 24 := by
      have : R * (R ^ 2 + 9 * R + 26) + 24 = (R + 3) * (R + 2) * (R + 4) := by ring
      rw [this]
      exact (Dvd.intro_left _ rfl).trans h3
    have := le_of_dvd_add (by norm_num) h4
    omega
  · have e3 : R + 4 - 1 = R + 3 := by omega
    have e4 : R + 4 - 2 = R + 2 := by omega
    have e5 : R + 4 - 3 = R + 1 := by omega
    rw [e3, e4, e5] at hd
    have hd' : (R + 4) * (R + 3) * (R + 2) * (R + 1) ∣ (R + 4) * (R + 3) * (R + 2) * ((R + 3) * (R + 2)) := by
      convert hd using 1 <;> ring
    have hpos : 0 < (R + 4) * (R + 3) * (R + 2) := by positivity
    have h3 := Nat.dvd_of_mul_dvd_mul_left hpos hd'
    have h4 : (R + 1) ∣ (R + 1) * (R + 4) + 2 := by
      have : (R + 1) * (R + 4) + 2 = (R + 3) * (R + 2) := by ring
      rw [this]; exact h3
    have := le_of_dvd_add (by norm_num) h4
    omega
  · have e3 : R + 5 - 1 = R + 4 := by omega
    have e4 : R + 5 - 2 = R + 3 := by omega
    have e5 : R + 5 - 3 = R + 2 := by omega
    rw [e3, e4, e5] at hd
    have hd' : (R + 4) * (R + 3) * (R + 2) * (R + 5) ∣ (R + 4) * (R + 3) * (R + 2) * ((R + 3) * (R + 2)) := by
      convert hd using 1 <;> ring
    have hpos : 0 < (R + 4) * (R + 3) * (R + 2) := by positivity
    have h3 := Nat.dvd_of_mul_dvd_mul_left hpos hd'
    have h4 : (R + 5) ∣ (R + 5) * R + 6 := by
      have : (R + 5) * R + 6 = (R + 3) * (R + 2) := by ring
      rw [this]; exact h3
    have := le_of_dvd_add (by norm_num) h4
    omega


/-- Reduction of `W = (q²-1)(q⁴-1)` modulo `q³ - 2`. -/
theorem dvd_fifteen_of_two (q d k : ℤ) (h1 : d ∣ q ^ 3 - 2) (h2 : d ∣ k * ((q ^ 2 - 1) * (q ^ 4 - 1))) :
    d ∣ k * 15 := by
  have h3 : d ∣ k * (-q ^ 2 - 2 * q + 5) := by
    have : k * (-q ^ 2 - 2 * q + 5) = k * ((q ^ 2 - 1) * (q ^ 4 - 1)) - (q ^ 3 - 2) * (k * (q ^ 3 - q + 2)) := by
      ring
    rw [this]
    exact dvd_sub h2 (Dvd.dvd.mul_right h1 _)
  have : k * 15 = (k * (10 + 3 * q)) * (q ^ 3 - 2) + (7 + 4 * q + 3 * q ^ 2) * (k * (-q ^ 2 - 2 * q + 5)) := by
    ring
  rw [this]
  exact dvd_add (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_left h3 _)

/-- Reduction of `W = (q²-1)(q⁴-1)` modulo `q³ + 2`. -/
theorem dvd_fifteen_of_neg_two (q d k : ℤ) (h1 : d ∣ q ^ 3 + 2) (h2 : d ∣ k * ((q ^ 2 - 1) * (q ^ 4 - 1))) :
    d ∣ k * 15 := by
  have h3 : d ∣ k * (-q ^ 2 + 2 * q + 5) := by
    have : k * (-q ^ 2 + 2 * q + 5) = k * ((q ^ 2 - 1) * (q ^ 4 - 1)) - (q ^ 3 + 2) * (k * (q ^ 3 - q - 2)) := by
      ring
    rw [this]
    exact dvd_sub h2 (Dvd.dvd.mul_right h1 _)
  have : k * 15 = (k * (-10 + 3 * q)) * (q ^ 3 + 2) + (7 - 4 * q + 3 * q ^ 2) * (k * (-q ^ 2 + 2 * q + 5)) := by
    ring
  rw [this]
  exact dvd_add (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_left h3 _)


/-- `n = 3`, integer form. -/
theorem int3 (q : ℤ) (hq : 8 ≤ q) (j : ℕ) (hj : j ≤ 2)
    (hd : (q ^ 3 + j) * (q ^ 3 + j - 1) * (q ^ 3 + j - 2) * (q ^ 3 + j - 3) ∣
      q ^ 9 * ((q ^ 2 - 1) * ((q ^ 4 - 1) * (q ^ 6 - 1)))) : False := by
  have hq3 : 512 ≤ q ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hq 3
    norm_num at this
    exact this
  have hpos1 : q ^ 3 ≠ 0 := by intro h; linarith
  have hpos2 : q ^ 3 - 1 ≠ 0 := by intro h; linarith
  have hpos3 : q ^ 3 + 1 ≠ 0 := by intro h; linarith
  interval_cases j
  · -- X = Q
    have hd' : (q ^ 3 * (q ^ 3 - 1)) * ((q ^ 3 - 2) * (q ^ 3 - 3)) ∣
        (q ^ 3 * (q ^ 3 - 1)) * (q ^ 6 * (q ^ 3 + 1) * ((q ^ 2 - 1) * (q ^ 4 - 1))) := by
      convert hd using 1 <;> ring
    have h3 := (mul_dvd_mul_iff_left (mul_ne_zero hpos1 hpos2)).mp hd'
    have h4 : (q ^ 3 - 2) ∣ q ^ 6 * (q ^ 3 + 1) * ((q ^ 2 - 1) * (q ^ 4 - 1)) :=
      (Dvd.intro _ rfl).trans h3
    have h5 : (q ^ 3 - 2) ∣ 12 * ((q ^ 2 - 1) * (q ^ 4 - 1)) := by
      have : 12 * ((q ^ 2 - 1) * (q ^ 4 - 1)) = q ^ 6 * (q ^ 3 + 1) * ((q ^ 2 - 1) * (q ^ 4 - 1)) -
          (q ^ 3 - 2) * ((q ^ 6 + 3 * q ^ 3 + 6) * ((q ^ 2 - 1) * (q ^ 4 - 1))) := by ring
      rw [this]
      exact dvd_sub h4 (Dvd.intro _ rfl)
    have h6 := dvd_fifteen_of_two q (q ^ 3 - 2) 12 (dvd_refl _) h5
    have := Int.le_of_dvd (by norm_num) h6
    omega
  · -- X = Q + 1
    have hd' : ((q ^ 3 + 1) * q ^ 3 * (q ^ 3 - 1)) * (q ^ 3 - 2) ∣
        ((q ^ 3 + 1) * q ^ 3 * (q ^ 3 - 1)) * (q ^ 6 * ((q ^ 2 - 1) * (q ^ 4 - 1))) := by
      convert hd using 1 <;> push_cast <;> ring
    have h3 := (mul_dvd_mul_iff_left (mul_ne_zero (mul_ne_zero hpos3 hpos1) hpos2)).mp hd'
    have h5 : (q ^ 3 - 2) ∣ 4 * ((q ^ 2 - 1) * (q ^ 4 - 1)) := by
      have : 4 * ((q ^ 2 - 1) * (q ^ 4 - 1)) = q ^ 6 * ((q ^ 2 - 1) * (q ^ 4 - 1)) -
          (q ^ 3 - 2) * ((q ^ 3 + 2) * ((q ^ 2 - 1) * (q ^ 4 - 1))) := by ring
      rw [this]
      exact dvd_sub h3 (Dvd.intro _ rfl)
    have h6 := dvd_fifteen_of_two q (q ^ 3 - 2) 4 (dvd_refl _) h5
    have := Int.le_of_dvd (by norm_num) h6
    omega
  · -- X = Q + 2
    have hd' : ((q ^ 3 + 1) * q ^ 3 * (q ^ 3 - 1)) * (q ^ 3 + 2) ∣
        ((q ^ 3 + 1) * q ^ 3 * (q ^ 3 - 1)) * (q ^ 6 * ((q ^ 2 - 1) * (q ^ 4 - 1))) := by
      convert hd using 1 <;> push_cast <;> ring
    have h3 := (mul_dvd_mul_iff_left (mul_ne_zero (mul_ne_zero hpos3 hpos1) hpos2)).mp hd'
    have h5 : (q ^ 3 + 2) ∣ 4 * ((q ^ 2 - 1) * (q ^ 4 - 1)) := by
      have : 4 * ((q ^ 2 - 1) * (q ^ 4 - 1)) = q ^ 6 * ((q ^ 2 - 1) * (q ^ 4 - 1)) -
          (q ^ 3 + 2) * ((q ^ 3 - 2) * ((q ^ 2 - 1) * (q ^ 4 - 1))) := by ring
      rw [this]
      exact dvd_sub h3 (Dvd.intro _ rfl)
    have h6 := dvd_fifteen_of_neg_two q (q ^ 3 + 2) 4 (dvd_refl _) h5
    have := Int.le_of_dvd (by norm_num) h6
    omega


/-- `n = 3`: `(X)_4 ∣ q⁹ (q²-1)(q⁴-1)(q⁶-1)` with `q³ ≤ X ≤ q³ + 2`, `q ≥ 8`, is impossible. -/
theorem arith_sp3 (q X : ℕ) (hq : 8 ≤ q) (h1 : q ^ 3 ≤ X) (h2 : X ≤ q ^ 3 + 2)
    (hd : X.descFactorial 4 ∣ q ^ 9 * ((q ^ 2 - 1) * ((q ^ 4 - 1) * (q ^ 6 - 1)))) : False := by
  have hq3 : 512 ≤ q ^ 3 := by
    have := Nat.pow_le_pow_left hq 3
    simpa using this
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hq4 : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hq6 : 1 ≤ q ^ 6 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨j, hj, rfl⟩ : ∃ j, j ≤ 2 ∧ X = q ^ 3 + j := ⟨X - q ^ 3, by omega, by omega⟩
  have hX : 4 ≤ q ^ 3 + j := by omega
  rw [descFactorial_four _ hX] at hd
  have h3 := Int.natCast_dvd_natCast.mpr hd
  have e1 : 1 ≤ q ^ 3 + j := by omega
  have e2 : 2 ≤ q ^ 3 + j := by omega
  have e3 : 3 ≤ q ^ 3 + j := by omega
  push_cast [Nat.cast_sub hq2, Nat.cast_sub hq4, Nat.cast_sub hq6, Nat.cast_sub e1, Nat.cast_sub e2,
    Nat.cast_sub e3] at h3
  exact int3 (q : ℤ) (by exact_mod_cast hq) j hj h3

end CFSG.Applications.LeanEval.FiveTransitive.DX
