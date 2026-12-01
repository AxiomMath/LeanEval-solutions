module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.GCDMonoid.Nat

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

theorem descFactorial_five (n : ℕ) (h : 4 ≤ n) :
    n.descFactorial 5 = n * ((n - 1) * ((n - 2) * ((n - 3) * (n - 4)))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
  ring

/-- `d = 3` arithmetic: `n = q^2` with `q ≥ 9` cannot satisfy `(n)_5 ∣ 2e q^3 (q^2-1)(q^3-1)`. -/
theorem arith_d3 (q e : ℕ) (hq : 9 ≤ q) (he : 2 * e ≤ q) (he1 : 1 ≤ e)
    (hdvd : (q ^ 2).descFactorial 5 ∣ 2 * e * (q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 - 1)))) : False := by
  have hq2 : 81 ≤ q ^ 2 := by nlinarith
  have hq3 : 729 ≤ q ^ 3 := by nlinarith
  obtain ⟨t, ht⟩ : ∃ t, q ^ 2 = t + 5 := ⟨q ^ 2 - 5, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, q ^ 3 = w + 1 := ⟨q ^ 3 - 1, by omega⟩
  have e1 : q ^ 2 - 1 = t + 4 := by omega
  have hpos : 0 < 2 * e * (q ^ 3 * ((q ^ 2 - 1) * (q ^ 3 - 1))) := by
    rw [e1, hw]; simp only [Nat.add_sub_cancel]
    have : 0 < w := by omega
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) this))
  have hle := Nat.le_of_dvd hpos hdvd
  rw [descFactorial_five _ (by omega)] at hle
  have e2 : q ^ 2 - 2 = t + 3 := by omega
  have e3 : q ^ 2 - 3 = t + 2 := by omega
  have e4 : q ^ 2 - 4 = t + 1 := by omega
  rw [e1, e2, e3, e4, ht] at hle
  rw [hw, Nat.add_sub_cancel] at hle
  -- cancel `t + 4`
  have h1 : (t + 5) * ((t + 3) * ((t + 2) * (t + 1))) * (t + 4) ≤ (2 * e * ((w + 1) * w)) * (t + 4) := by
    nlinarith [hle]
  have h2 := Nat.le_of_mul_le_mul_right h1 (by omega)
  have hwq : w + 1 = q * (t + 5) := by rw [← hw, ← ht]; ring
  have hwlt : w < q ^ 3 := by omega
  have h3 : (t + 5) * ((t + 3) * ((t + 2) * (t + 1))) ≤ (t + 5) * (q * q * w) := by
    calc _ ≤ 2 * e * ((w + 1) * w) := h2
      _ = (t + 5) * (2 * e * q * w) := by rw [hwq]; ring
      _ ≤ (t + 5) * (q * q * w) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        nlinarith
  have h4 := Nat.le_of_mul_le_mul_left h3 (by omega)
  have h5 : (t + 3) * ((t + 2) * (t + 1)) ≤ q * q * q ^ 3 := by
    refine h4.trans (Nat.mul_le_mul_left _ hwlt.le)
  have h6 : q * q * q ^ 3 = q * (t + 5) * (t + 5) := by
    have : q * q * q ^ 3 = q * (q ^ 2) * (q ^ 2) := by ring
    rw [this, ht]
  have h7 : 9 * q ≤ q * q := Nat.mul_le_mul_right _ hq
  have h8 : 9 * q ≤ t + 5 := by nlinarith
  have h9 : 9 * (q * (t + 5) * (t + 5)) ≤ (t + 5) * (t + 5) * (t + 5) := by
    have := Nat.mul_le_mul_right ((t + 5) * (t + 5)) h8
    nlinarith [this]
  have h10 : 9 * ((t + 3) * ((t + 2) * (t + 1))) ≤ (t + 5) * (t + 5) * (t + 5) := by
    rw [h6] at h5; nlinarith [h5, h9]
  have ht76 : 76 ≤ t := by omega
  nlinarith [h10, ht76, Nat.zero_le t]

/-- `gcd (n-1)(n-2)(n-3)(n-4)` with `n` divides `24`. -/
theorem gcd_four_dvd (n : ℕ) (hn : 4 ≤ n) :
    Nat.gcd ((n - 1) * ((n - 2) * ((n - 3) * (n - 4)))) n ∣ 24 := by
  have hi : ∀ i, i ≤ n → Nat.gcd (n - i) n ∣ i := by
    intro i hi
    have h1 : Nat.gcd (n - i) n ∣ n - i := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (n - i) n ∣ n := Nat.gcd_dvd_right _ _
    have := Nat.dvd_sub h2 h1
    rwa [Nat.sub_sub_self hi] at this
  have step : ∀ a b : ℕ, Nat.gcd (a * b) n ∣ Nat.gcd a n * Nat.gcd b n := by
    intro a b
    rw [Nat.gcd_comm _ n, Nat.gcd_comm a n, Nat.gcd_comm b n]
    exact _root_.gcd_mul_dvd_mul_gcd n a b
  have h1 := hi 1 (by omega)
  have h2 := hi 2 (by omega)
  have h3 := hi 3 (by omega)
  have h4 := hi 4 (by omega)
  calc Nat.gcd ((n - 1) * ((n - 2) * ((n - 3) * (n - 4)))) n
      ∣ Nat.gcd (n - 1) n * Nat.gcd ((n - 2) * ((n - 3) * (n - 4))) n := step _ _
    _ ∣ 1 * (2 * (3 * 4)) := by
        apply mul_dvd_mul h1
        exact (step _ _).trans (mul_dvd_mul h2 ((step _ _).trans (mul_dvd_mul h3 h4)))
    _ = 24 := by norm_num

/-- A divisor `W` of `n * K` has `W ≤ gcd(W, n) * K`. -/
theorem le_gcd_mul_of_dvd (W n K : ℕ) (hK : 0 < K) (h : W ∣ n * K) : W ≤ Nat.gcd W n * K := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp
  have hg : 0 < Nat.gcd W n := Nat.gcd_pos_of_pos_left _ hW
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨W1, hW1⟩ := Nat.gcd_dvd_left W n
  obtain ⟨n1, hn1⟩ := Nat.gcd_dvd_right W n
  generalize Nat.gcd W n = g at *
  have hW1' : W / g = W1 := by rw [hW1]; exact Nat.mul_div_cancel_left _ hg
  have hn1' : n / g = n1 := by rw [hn1]; exact Nat.mul_div_cancel_left _ hg
  rw [hW1', hn1'] at hcop
  have hd : W1 ∣ K := by
    have : g * W1 ∣ g * (n1 * K) := by
      rw [← hW1, ← mul_assoc, ← hn1]; exact h
    have h' := Nat.dvd_of_mul_dvd_mul_left hg this
    exact hcop.dvd_of_dvd_mul_left h'
  calc W = g * W1 := hW1
    _ ≤ g * K := Nat.mul_le_mul_left _ (Nat.le_of_dvd hK hd)

theorem arith_d4 (q e : ℕ) (hq : 5 ≤ q) (he : 2 * e ≤ q) (he1 : 1 ≤ e) (h5 : q = 5 → e = 1)
    (hdvd : (q ^ 3).descFactorial 5 ∣ q ^ 6 * (2 * e * ((q ^ 2 - 1) * ((q ^ 3 - 1) * (q ^ 4 - 1))))) :
    False := by
  have hn : 125 ≤ q ^ 3 := by nlinarith [Nat.pow_le_pow_left hq 3]
  rw [descFactorial_five _ (by omega)] at hdvd
  set n := q ^ 3 with hndef
  set K := 2 * e * ((q ^ 2 - 1) * ((q ^ 3 - 1) * (q ^ 4 - 1))) with hK
  have hKpos : 0 < K := by
    have a1 : 0 < q ^ 2 - 1 := by have : 25 ≤ q ^ 2 := by nlinarith
                                  omega
    have a2 : 0 < q ^ 3 - 1 := by omega
    have a3 : 0 < q ^ 4 - 1 := by have : 625 ≤ q ^ 4 := by nlinarith [Nat.pow_le_pow_left hq 4]
                                  omega
    exact Nat.mul_pos (by omega) (Nat.mul_pos a1 (Nat.mul_pos a2 a3))
  have hq6 : q ^ 6 = n * n := by rw [hndef]; ring
  rw [hq6, mul_assoc] at hdvd
  have hdvd2 : (n - 1) * ((n - 2) * ((n - 3) * (n - 4))) ∣ n * K := by
    have : n * ((n - 1) * ((n - 2) * ((n - 3) * (n - 4)))) ∣ n * (n * K) := hdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) this
  have hW := le_gcd_mul_of_dvd _ _ _ hKpos hdvd2
  have hg := Nat.le_of_dvd (by norm_num) (gcd_four_dvd n (by omega))
  have hW24 : (n - 1) * ((n - 2) * ((n - 3) * (n - 4))) ≤ 24 * K :=
    hW.trans (Nat.mul_le_mul_right _ hg)
  rcases Nat.lt_or_ge q 6 with h6 | h6
  · have hq5 : q = 5 := by omega
    have := h5 hq5
    subst this; subst hq5
    simp only [hK, hndef] at hW24
    norm_num at hW24
  · -- generic size estimate
    have hKle : K ≤ q * (q ^ 2 * (q ^ 3 * q ^ 4)) := by
      rw [hK]
      exact Nat.mul_le_mul he (Nat.mul_le_mul (Nat.sub_le _ _)
        (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)))
    obtain ⟨x, hx⟩ : ∃ x, n = x + 4 := ⟨n - 4, by omega⟩
    have e1 : n - 1 = x + 3 := by omega
    have e2 : n - 2 = x + 2 := by omega
    have e3 : n - 3 = x + 1 := by omega
    have e4 : n - 4 = x := by omega
    rw [e1, e2, e3, e4] at hW24
    have hqq : q ^ 3 * q ^ 3 * q = q ^ 3 * (q ^ 3 * q) := by ring
    have h10 : q * (q ^ 2 * (q ^ 3 * q ^ 4)) = q * (n * n * n) := by rw [hndef]; ring
    have hq36 : 36 * q ≤ n := by
      rw [hndef]; nlinarith [Nat.mul_le_mul h6 h6]
    have hx212 : 216 ≤ x + 4 := by rw [← hx, hndef]; nlinarith [Nat.pow_le_pow_left h6 3]
    have hA : 36 * (q * (n * n * n)) ≤ n * (n * n * n) := by
      have := Nat.mul_le_mul_right (n * n * n) hq36
      nlinarith [this]
    rw [h10] at hKle
    have hB : 36 * (24 * K) ≤ 24 * (n * (n * n * n)) := by nlinarith [hKle, hA]
    rw [hx] at hB
    have hx212' : 212 ≤ x := by omega
    have p1 : 212 * x ^ 3 ≤ x ^ 4 :=
      calc 212 * x ^ 3 = x ^ 3 * 212 := by ring
        _ ≤ x ^ 3 * x := Nat.mul_le_mul_left _ hx212'
        _ = x ^ 4 := by ring
    have p2 : 212 * x ^ 2 ≤ x ^ 3 :=
      calc 212 * x ^ 2 = x ^ 2 * 212 := by ring
        _ ≤ x ^ 2 * x := Nat.mul_le_mul_left _ hx212'
        _ = x ^ 3 := by ring
    have p3 : 212 * x ≤ x ^ 2 :=
      calc 212 * x = x * 212 := by ring
        _ ≤ x * x := Nat.mul_le_mul_left _ hx212'
        _ = x ^ 2 := by ring
    clear_value n K
    have e5 : (x + 4) * ((x + 4) * (x + 4) * (x + 4)) = (x + 4) ^ 4 := by ring
    have e6 : 2 * (x + 4) ^ 4 = 2 * x ^ 4 + 32 * x ^ 3 + 192 * x ^ 2 + 512 * x + 512 := by ring
    have e7 : 3 * ((x + 3) * ((x + 2) * ((x + 1) * x))) = 3 * x ^ 4 + 18 * x ^ 3 + 33 * x ^ 2 + 18 * x := by
      ring
    rw [e5] at hB
    generalize (x + 3) * ((x + 2) * ((x + 1) * x)) = Wv at hW24 e7
    have e8 : 24 * (x + 4) ^ 4 = 12 * (2 * (x + 4) ^ 4) := by ring
    linarith [p1, p2, p3, e6, e7, e8, hW24, hB]

end CFSG.Applications.LeanEval.FiveTransitive.Patton
