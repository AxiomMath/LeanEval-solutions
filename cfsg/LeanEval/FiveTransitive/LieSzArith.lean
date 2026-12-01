module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

theorem descFactorial_five_eq (x : ℕ) :
    (x + 4).descFactorial 5 = (x + 4) * (x + 3) * (x + 2) * (x + 1) * x := by
  simp [Nat.descFactorial_succ]
  ring

/-- The 2-part of `(n)_5` is at most `8 n`. -/
theorem two_part_le (n : ℕ) (hn : 5 ≤ n) :
    ∃ b w : ℕ, Odd w ∧ n.descFactorial 5 = 8 * 2 ^ b * w ∧ 2 ^ b ≤ n := by
  have hc : n.descFactorial 5 = (5).factorial * n.choose 5 :=
    Nat.descFactorial_eq_factorial_mul_choose _ _
  have hc0 : n.choose 5 ≠ 0 := (Nat.choose_pos hn).ne'
  obtain ⟨b, c', hc', hcc⟩ := Nat.exists_eq_two_pow_mul_odd hc0
  have hb : b ≤ Nat.log 2 n := by
    have h1 := (Nat.factorization_choose_le_log (p := 2) (n := n) (k := 5))
    rw [hcc, Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hc'.pos.ne',
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two] at h1
    have h2 : c'.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by simpa [Nat.odd_iff, Nat.dvd_iff_mod_eq_zero] using hc')
    simpa [h2] using h1
  refine ⟨b, 15 * c', ?_, ?_, ?_⟩
  · exact (by decide : Odd 15).mul hc'
  · rw [hc, hcc]; simp [Nat.factorial]; ring
  · calc 2 ^ b ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hb
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)

theorem sixteen_mul_le_two_pow (f : ℕ) (hf : 7 ≤ f) : 16 * f ≤ 2 ^ f := by
  induction f, hf using Nat.le_induction with
  | base => norm_num
  | succ f hf ih => rw [pow_succ]; omega

/-- Arithmetic core for the Suzuki groups: `n ≥ 81`, `n ≥ q = 2^f`, `f ≥ 3` and
`(n)_5 ∣ q² (q²+1)(q-1) f` is impossible. -/
theorem suz_arith (f n : ℕ) (hf3 : 3 ≤ f) (hq : 2 ^ f ≤ n) (h81 : 81 ≤ n)
    (hdvd : n.descFactorial 5 ∣ (2 ^ f) ^ 2 * (((2 ^ f) ^ 2 + 1) * (2 ^ f - 1) * f)) : False := by
  obtain ⟨b, w, hw, hdesc, hb⟩ := two_part_le n (by omega)
  have hwd : w ∣ (2 ^ f) ^ 2 * (((2 ^ f) ^ 2 + 1) * (2 ^ f - 1) * f) := by
    refine Dvd.dvd.trans ?_ hdvd
    rw [hdesc]
    exact Dvd.intro_left _ rfl
  have hcop : Nat.Coprime w ((2 ^ f) ^ 2) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.pow_right
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      (by intro h; have := Nat.odd_iff.1 hw; omega))
  have hwd' : w ∣ ((2 ^ f) ^ 2 + 1) * (2 ^ f - 1) * f := hcop.dvd_of_dvd_mul_left hwd
  have hpos : 0 < ((2 ^ f) ^ 2 + 1) * (2 ^ f - 1) * f := by
    have : 1 < 2 ^ f := Nat.one_lt_two_pow (by omega)
    have : 0 < 2 ^ f - 1 := by omega
    positivity
  have hwle := Nat.le_of_dvd hpos hwd'
  obtain ⟨x, rfl⟩ : ∃ x, n = x + 4 := ⟨n - 4, by omega⟩
  rw [descFactorial_five_eq] at hdesc
  have hmain : (x + 4) * ((x + 3) * (x + 2) * (x + 1) * x) ≤
      (x + 4) * (8 * (((2 ^ f) ^ 2 + 1) * (2 ^ f - 1) * f)) := by
    calc (x + 4) * ((x + 3) * (x + 2) * (x + 1) * x)
        = (x + 4) * (x + 3) * (x + 2) * (x + 1) * x := by ring
      _ = 8 * 2 ^ b * w := hdesc
      _ ≤ 8 * (x + 4) * (((2 ^ f) ^ 2 + 1) * (2 ^ f - 1) * f) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 8 hb) hwle
      _ = (x + 4) * (8 * (((2 ^ f) ^ 2 + 1) * (2 ^ f - 1) * f)) := by ring
  have h4 := Nat.le_of_mul_le_mul_left hmain (by omega)
  rcases Nat.lt_or_ge f 7 with hf7 | hf7
  · -- q ≤ 64
    have hq64 : 2 ^ f ≤ 64 := by
      calc 2 ^ f ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 64 := by norm_num
    have h1 : ((2 ^ f) ^ 2 + 1) * (2 ^ f - 1) * f ≤ (64 ^ 2 + 1) * (64 - 1) * 6 := by
      have := Nat.pow_le_pow_left hq64 2
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h2 : 80 * 79 * 78 * 77 ≤ (x + 3) * (x + 2) * (x + 1) * x := by
      have a : 80 ≤ x + 3 := by omega
      have b : 79 ≤ x + 2 := by omega
      have c : 78 ≤ x + 1 := by omega
      have d : 77 ≤ x := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a b) c) d
    omega
  · have h16 := sixteen_mul_le_two_pow f hf7
    have hq128 : 128 ≤ 2 ^ f := by
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf7
    generalize 2 ^ f = q at *
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 4 := ⟨q - 4, by omega⟩
    have hx : r ≤ x := by omega
    have e1 : r + 4 - 1 = r + 3 := by omega
    rw [e1] at h4
    have h5 : (r + 3) * (r + 2) * (r + 1) * r ≤ (x + 3) * (x + 2) * (x + 1) * x := by
      gcongr <;> omega
    have h6 : (r + 3) * (2 * ((r + 2) * (r + 1) * r)) ≤ (r + 3) * ((r + 4) * ((r + 4) ^ 2 + 1)) := by
      have h7 : 2 * ((r + 3) * (r + 2) * (r + 1) * r) ≤
          2 * (8 * (((r + 4) ^ 2 + 1) * (r + 3) * f)) := Nat.mul_le_mul_left 2 (h5.trans h4)
      have h8 : 16 * f * (((r + 4) ^ 2 + 1) * (r + 3)) ≤ (r + 4) * (((r + 4) ^ 2 + 1) * (r + 3)) :=
        Nat.mul_le_mul_right _ h16
      calc (r + 3) * (2 * ((r + 2) * (r + 1) * r)) = 2 * ((r + 3) * (r + 2) * (r + 1) * r) := by ring
        _ ≤ 2 * (8 * (((r + 4) ^ 2 + 1) * (r + 3) * f)) := h7
        _ = 16 * f * (((r + 4) ^ 2 + 1) * (r + 3)) := by ring
        _ ≤ (r + 4) * (((r + 4) ^ 2 + 1) * (r + 3)) := h8
        _ = (r + 3) * ((r + 4) * ((r + 4) ^ 2 + 1)) := by ring
    have h9 := Nat.le_of_mul_le_mul_left h6 (by omega)
    nlinarith [Nat.mul_le_mul hq128 hq128]

end CFSG.Applications.LeanEval.FiveTransitive
