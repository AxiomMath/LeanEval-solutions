module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Siegel

/-- Core inequality with `q = c+1`, `A = q^(r-1) ≥ q^3`. -/
theorem core_arith (c A S Z P : ℕ) (hc : 1 ≤ c) (hA : (c + 1) ^ 3 ≤ A)
    (hZ : Z ≤ (c + 1) * A ^ 2 + c * A)
    (hP : P + (Z - 1) * (c * A ^ 2) ≤ (Z - 1) * Z)
    (hS : S * ((c + 1) * ((c + 1) ^ 2 - 1)) ≤ P) : S * (c + 1) ^ 2 ≤ 2 * A ^ 4 := by
  have hq1 : (c + 1) ^ 2 - 1 = c * (c + 2) := by
    apply Nat.sub_eq_of_eq_add; ring
  rw [hq1] at hS
  have hz : (Z - 1) * Z ≤ (Z - 1) * ((c + 1) * A ^ 2 + c * A) := Nat.mul_le_mul_left _ hZ
  have h1 : P ≤ (Z - 1) * (A ^ 2 + c * A) := by
    have : (Z - 1) * ((c + 1) * A ^ 2 + c * A) = (Z - 1) * (c * A ^ 2) + (Z - 1) * (A ^ 2 + c * A) := by
      ring
    omega
  have hz1 : Z - 1 ≤ (c + 1) * A ^ 2 + c * A := (Nat.sub_le _ _).trans hZ
  have h2 : P ≤ ((c + 1) * A ^ 2 + c * A) * (A ^ 2 + c * A) :=
    h1.trans (Nat.mul_le_mul_right _ hz1)
  have h3 : S * ((c + 1) * (c * (c + 2))) ≤ ((c + 1) * A ^ 2 + c * A) * (A ^ 2 + c * A) :=
    hS.trans h2
  -- key size estimate
  have hA2 : 2 * (c + 1) ≤ A := by
    have : 2 * (c + 1) ≤ (c + 1) ^ 3 := by nlinarith
    omega
  have hA4 : 4 * (c + 1) ≤ A := by
    have : 4 * (c + 1) ≤ (c + 1) ^ 3 := by nlinarith
    omega
  have key0 : (c + 1) * (((c + 1) * A + c) * (A + c)) ≤ 2 * A ^ 2 * (c * (c + 2)) := by
    nlinarith [Nat.mul_le_mul hA4 hA4, Nat.mul_le_mul_left c hA4, Nat.mul_le_mul_left (c * c) hA4,
      Nat.mul_le_mul_left (c * c * A) hA4, Nat.mul_le_mul_left (c * A) hA4]
  have key : (c + 1) * (((c + 1) * A ^ 2 + c * A) * (A ^ 2 + c * A)) ≤ 2 * A ^ 4 * (c * (c + 2)) := by
    have := Nat.mul_le_mul_left (A ^ 2) key0
    calc (c + 1) * (((c + 1) * A ^ 2 + c * A) * (A ^ 2 + c * A))
        = A ^ 2 * ((c + 1) * (((c + 1) * A + c) * (A + c))) := by ring
      _ ≤ A ^ 2 * (2 * A ^ 2 * (c * (c + 2))) := this
      _ = _ := by ring
  have h4 : S * (c + 1) ^ 2 * (c * (c + 2)) ≤ 2 * A ^ 4 * (c * (c + 2)) := by
    calc S * (c + 1) ^ 2 * (c * (c + 2)) = (c + 1) * (S * ((c + 1) * (c * (c + 2)))) := by ring
      _ ≤ (c + 1) * (((c + 1) * A ^ 2 + c * A) * (A ^ 2 + c * A)) := Nat.mul_le_mul_left _ h3
      _ ≤ _ := key
  exact Nat.le_of_mul_le_mul_right h4 (by positivity)

theorem arith_wrap (q r Z P S : ℕ) (hq : 2 ≤ q) (hr : 4 ≤ r)
    (hZ : Z * q ≤ q * (q * (q ^ (r - 1)) ^ 2 + (q - 1) * q ^ (r - 1)))
    (hP : P + (Z - 1) * ((q - 1) * q ^ (2 * r - 2)) ≤ (Z - 1) * Z)
    (hS : S * (q * (q ^ 2 - 1)) ≤ P) : S ≤ 2 * q ^ (4 * r - 6) := by
  obtain ⟨c, rfl⟩ : ∃ c, q = c + 1 := ⟨q - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 4 := ⟨r - 4, by omega⟩
  have e1 : t + 4 - 1 = t + 3 := by omega
  have e2 : 2 * (t + 4) - 2 = 2 * (t + 3) := by omega
  have e3 : 4 * (t + 4) - 6 = 4 * (t + 3) - 2 := by omega
  rw [e1] at hZ
  rw [e2] at hP
  rw [e3]
  have hZ' : Z ≤ (c + 1) * ((c + 1) ^ (t + 3)) ^ 2 + c * (c + 1) ^ (t + 3) := by
    have : Z * (c + 1) ≤ (c + 1) * (((c + 1) * ((c + 1) ^ (t + 3)) ^ 2 + (c + 1 - 1) * (c + 1) ^ (t + 3))) := hZ
    rw [Nat.add_sub_cancel] at this
    rw [mul_comm Z] at this
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hP' : P + (Z - 1) * (c * ((c + 1) ^ (t + 3)) ^ 2) ≤ (Z - 1) * Z := by
    have : (c + 1) ^ (2 * (t + 3)) = ((c + 1) ^ (t + 3)) ^ 2 := by rw [← pow_mul]; ring_nf
    rw [this, Nat.add_sub_cancel] at hP
    exact hP
  have hS' : S * ((c + 1) * ((c + 1) ^ 2 - 1)) ≤ P := hS
  have hA : (c + 1) ^ 3 ≤ (c + 1) ^ (t + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hc : 1 ≤ c := by omega
  have := core_arith c _ S Z P hc hA hZ' hP' hS'
  have h4 : ((c + 1) ^ (t + 3)) ^ 4 = (c + 1) ^ 2 * (c + 1) ^ (4 * (t + 3) - 2) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [h4] at this
  have : S * (c + 1) ^ 2 ≤ (2 * (c + 1) ^ (4 * (t + 3) - 2)) * (c + 1) ^ 2 := by
    calc S * (c + 1) ^ 2 ≤ 2 * ((c + 1) ^ 2 * (c + 1) ^ (4 * (t + 3) - 2)) := this
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right this (by positivity)

theorem zbound_plus (q t Z : ℕ) (hq : 1 ≤ q)
    (h : Z * q = q ^ (t + 1 + 1) + (q ^ (t + 1) - 1) * q ^ (t + 1)) :
    Z * q ≤ q * (q * (q ^ t) ^ 2 + (q - 1) * q ^ t) := by
  have hA : 1 ≤ q ^ t := Nat.one_le_pow _ _ hq
  have hqA : 1 ≤ q ^ (t + 1) := Nat.one_le_pow _ _ hq
  rw [h]
  apply le_of_eq
  zify [hq, hA, hqA]
  ring

theorem zbound_minus (q t Z : ℕ) (hq : 1 ≤ q)
    (h : Z * q = q ^ (t + 1) + q ^ 2 * (q ^ t - 1) * q ^ t) :
    Z * q ≤ q * (q * (q ^ t) ^ 2 + (q - 1) * q ^ t) := by
  have hA : 1 ≤ q ^ t := Nat.one_le_pow _ _ hq
  rw [h]
  zify [hq, hA]
  have h1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have : (0 : ℤ) ≤ (q : ℤ) * (q - 1) * (q : ℤ) ^ t := by
    have : (0 : ℤ) ≤ (q : ℤ) - 1 := by linarith
    positivity
  have e : (q : ℤ) ^ (t + 1) = q * (q : ℤ) ^ t := pow_succ' _ _
  have e2 : ((q : ℤ) ^ t) ^ 2 = (q : ℤ) ^ t * (q : ℤ) ^ t := sq _
  rw [e]
  nlinarith

end CFSG.Applications.LeanEval.FiveTransitive.Siegel
