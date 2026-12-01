module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

theorem coprime_three_pow {c : ℕ} (hc : ¬ 3 ∣ c) (t : ℕ) : Nat.Coprime c (3 ^ t) :=
  Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hc).symm

/-- Key divisibility step: strip the `3`-part. -/
theorem ree_strip {X s a c M t : ℕ} (hX : X = 3 ^ s * a * c) (hdiv : X ∣ 3 ^ t * M)
    (hc : ¬ 3 ∣ c) (ha : 0 < a) : ∃ e r, ¬ 3 ∣ r ∧ a = 3 ^ e * r ∧ r * c ∣ M := by
  obtain ⟨e, r, hr, har⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' 3 (by norm_num)
  refine ⟨e, r, hr, har, ?_⟩
  have h1 : r * c ∣ 3 ^ t * M := by
    refine Dvd.dvd.trans ?_ hdiv
    rw [hX, har]
    exact ⟨3 ^ s * 3 ^ e, by ring⟩
  have hcop : Nat.Coprime (r * c) (3 ^ t) :=
    Nat.Coprime.mul_left (coprime_three_pow hr t) (coprime_three_pow hc t)
  exact hcop.dvd_of_dvd_mul_left h1

theorem three_pow_le {k : ℕ} (hk : 2 ≤ k) {e : ℕ} (h : 3 ^ e ∣ k * (k - 1)) : 3 ^ e ≤ k := by
  by_cases h3 : 3 ∣ k
  · have hn : ¬ 3 ∣ (k - 1) := by
      intro h'
      have := (Nat.dvd_sub h3 h')
      omega
    have hcop : Nat.Coprime (3 ^ e) (k - 1) := (coprime_three_pow hn e).symm
    exact Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right h)
  · by_cases h3' : 3 ∣ (k - 1)
    · have hcop : Nat.Coprime (3 ^ e) k := (coprime_three_pow h3 e).symm
      have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left h)
      omega
    · have hcop : Nat.Coprime (3 ^ e) (k * (k - 1)) :=
        Nat.Coprime.mul_right (coprime_three_pow h3 e).symm (coprime_three_pow h3' e).symm
      have := Nat.Coprime.eq_one_of_dvd hcop h
      omega

theorem not_three_dvd_mul {a b : ℕ} (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b) : ¬ 3 ∣ a * b := by
  intro h
  rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h with h | h
  · exact ha h
  · exact hb h

/-- If `n(n-1)(n-2)(n-3)` divides `3^t * M` then `(n-3)(n-2)(n-1) ≤ 3 M`. -/
theorem ree_W {n t M : ℕ} (hn : 4 ≤ n) (hM : 0 < M)
    (hd : n * (n - 1) * (n - 2) * (n - 3) ∣ 3 ^ t * M) : (n - 3) * (n - 2) * (n - 1) ≤ 3 * M := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have e1 : 3 * (j + 2) - 1 = 3 * j + 5 := by omega
    have e2 : 3 * (j + 2) - 2 = 3 * j + 4 := by omega
    have e3 : 3 * (j + 2) - 3 = 3 * j + 3 := by omega
    rw [e1, e2, e3] at hd ⊢
    have hX : 3 * (j + 2) * (3 * j + 5) * (3 * j + 4) * (3 * j + 3) =
        3 ^ 2 * ((j + 2) * (j + 1)) * ((3 * j + 5) * (3 * j + 4)) := by ring
    have hc : ¬ 3 ∣ (3 * j + 5) * (3 * j + 4) :=
      not_three_dvd_mul (by omega) (by omega)
    obtain ⟨e, r, hr, har, hrc⟩ := ree_strip hX hd hc (by positivity)
    have h3e : 3 ^ e ≤ j + 2 := three_pow_le (k := j + 2) (by omega) (e := e)
      ⟨r, by simpa using har⟩
    have hrj : j + 1 ≤ r := by
      have : (j + 2) * (j + 1) ≤ (j + 2) * r := by
        rw [har]; exact Nat.mul_le_mul_right _ h3e
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hle := Nat.le_of_dvd hM hrc
    have : (j + 1) * ((3 * j + 5) * (3 * j + 4)) ≤ M :=
      le_trans (Nat.mul_le_mul_right _ hrj) hle
    nlinarith
  · obtain ⟨j, rfl⟩ : ∃ j, n = 3 * j + 4 := ⟨(n - 4) / 3, by omega⟩
    have e1 : 3 * j + 4 - 1 = 3 * j + 3 := by omega
    have e2 : 3 * j + 4 - 2 = 3 * j + 2 := by omega
    have e3 : 3 * j + 4 - 3 = 3 * j + 1 := by omega
    rw [e1, e2, e3] at hd ⊢
    have hX : (3 * j + 4) * (3 * j + 3) * (3 * j + 2) * (3 * j + 1) =
        3 ^ 1 * (j + 1) * ((3 * j + 4) * (3 * j + 2) * (3 * j + 1)) := by ring
    have hc : ¬ 3 ∣ (3 * j + 4) * (3 * j + 2) * (3 * j + 1) :=
      not_three_dvd_mul (not_three_dvd_mul (by omega) (by omega)) (by omega)
    obtain ⟨e, r, hr, -, hrc⟩ := ree_strip hX hd hc (by positivity)
    have hr0 : 1 ≤ r := Nat.pos_of_ne_zero (by rintro rfl; exact hr (dvd_zero 3))
    have hle := Nat.le_of_dvd hM hrc
    have : (3 * j + 4) * (3 * j + 2) * (3 * j + 1) ≤ M :=
      le_trans (Nat.le_mul_of_pos_left _ hr0) hle
    nlinarith
  · obtain ⟨j, rfl⟩ : ∃ j, n = 3 * j + 5 := ⟨(n - 5) / 3, by omega⟩
    have e1 : 3 * j + 5 - 1 = 3 * j + 4 := by omega
    have e2 : 3 * j + 5 - 2 = 3 * j + 3 := by omega
    have e3 : 3 * j + 5 - 3 = 3 * j + 2 := by omega
    rw [e1, e2, e3] at hd ⊢
    have hX : (3 * j + 5) * (3 * j + 4) * (3 * j + 3) * (3 * j + 2) =
        3 ^ 1 * (j + 1) * ((3 * j + 5) * (3 * j + 4) * (3 * j + 2)) := by ring
    have hc : ¬ 3 ∣ (3 * j + 5) * (3 * j + 4) * (3 * j + 2) :=
      not_three_dvd_mul (not_three_dvd_mul (by omega) (by omega)) (by omega)
    obtain ⟨e, r, hr, -, hrc⟩ := ree_strip hX hd hc (by positivity)
    have hr0 : 1 ≤ r := Nat.pos_of_ne_zero (by rintro rfl; exact hr (dvd_zero 3))
    have hle := Nat.le_of_dvd hM hrc
    have : (3 * j + 5) * (3 * j + 4) * (3 * j + 2) ≤ M :=
      le_trans (Nat.le_mul_of_pos_left _ hr0) hle
    nlinarith

theorem descFactorial_four' (n : ℕ) :
    n.descFactorial 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  simp [Nat.descFactorial_succ]
  ring

theorem ree_numeric {q u : ℕ} (hq : 27 ≤ q) (hu : 78 ≤ u)
    (hW : u * (u + 1) * (u + 2) ≤ 3 * ((q ^ 3 + 1) * (q - 1)))
    (hge : q ^ 3 ≤ (u + 3) * (u + 2)) : False := by
  have hM : (q ^ 3 + 1) * (q - 1) ≤ q ^ 4 := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h : r ≤ (r + 1) ^ 3 := le_trans (Nat.le_succ r) (Nat.le_self_pow (by norm_num) _)
    nlinarith [h]
  have h1 : u ^ 3 ≤ 3 * q ^ 4 := by
    have : u ^ 3 ≤ u * (u + 1) * (u + 2) := by nlinarith
    omega
  have h2 : 100 * q ^ 3 ≤ 107 * u ^ 2 := by nlinarith
  have h3 : (100 * q ^ 3) ^ 3 ≤ (107 * u ^ 2) ^ 3 := Nat.pow_le_pow_left h2 3
  have h4 : (u ^ 3) ^ 2 ≤ (3 * q ^ 4) ^ 2 := Nat.pow_le_pow_left h1 2
  have h5 : 1000000 * q ^ 9 ≤ 107 ^ 3 * (u ^ 3) ^ 2 := by
    calc 1000000 * q ^ 9 = (100 * q ^ 3) ^ 3 := by ring
      _ ≤ (107 * u ^ 2) ^ 3 := h3
      _ = 107 ^ 3 * (u ^ 3) ^ 2 := by ring
  have h6 : 1000000 * q ^ 9 ≤ 107 ^ 3 * (9 * q ^ 8) := by
    calc 1000000 * q ^ 9 ≤ 107 ^ 3 * (u ^ 3) ^ 2 := h5
      _ ≤ 107 ^ 3 * (3 * q ^ 4) ^ 2 := Nat.mul_le_mul_left _ h4
      _ = 107 ^ 3 * (9 * q ^ 8) := by ring
  have hq8 : 0 < q ^ 8 := by positivity
  have h7 : 1000000 * q ≤ 107 ^ 3 * 9 := by
    have : (1000000 * q) * q ^ 8 ≤ (107 ^ 3 * 9) * q ^ 8 := by
      calc (1000000 * q) * q ^ 8 = 1000000 * q ^ 9 := by ring
        _ ≤ 107 ^ 3 * (9 * q ^ 8) := h6
        _ = (107 ^ 3 * 9) * q ^ 8 := by ring
    exact Nat.le_of_mul_le_mul_right this hq8
  omega

/-- `(n)_4 ∣ |N|` with `|N| = q^3 (q^3+1)(q-1)`, `q = 3^f ≥ 27`, forces `n(n-1) < q^3`. -/
theorem ree_n_lt {f n : ℕ} (hf : 3 ≤ f) (hn : 81 ≤ n)
    (hd : n.descFactorial 4 ∣ (3 ^ f) ^ 3 * ((3 ^ f) ^ 3 + 1) * (3 ^ f - 1)) :
    n * (n - 1) < (3 ^ f) ^ 3 := by
  by_contra hcon
  push Not at hcon
  have hq : 27 ≤ 3 ^ f := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  rw [descFactorial_four'] at hd
  have hd' : n * (n - 1) * (n - 2) * (n - 3) ∣
      3 ^ (3 * f) * (((3 ^ f) ^ 3 + 1) * (3 ^ f - 1)) := by
    have : (3 ^ f) ^ 3 * ((3 ^ f) ^ 3 + 1) * (3 ^ f - 1) =
        3 ^ (3 * f) * (((3 ^ f) ^ 3 + 1) * (3 ^ f - 1)) := by
      have h3f : (3 ^ f) ^ 3 = 3 ^ (3 * f) := by rw [← pow_mul, mul_comm]
      rw [h3f]; ring
    rwa [this] at hd
  have hMpos : 0 < ((3 ^ f) ^ 3 + 1) * (3 ^ f - 1) := by
    apply Nat.mul_pos (by positivity); omega
  have hW := ree_W (by omega) hMpos hd'
  obtain ⟨u, rfl⟩ : ∃ u, n = u + 3 := ⟨n - 3, by omega⟩
  have e1 : u + 3 - 3 = u := by omega
  have e2 : u + 3 - 2 = u + 1 := by omega
  have e3 : u + 3 - 1 = u + 2 := by omega
  rw [e1, e2, e3] at hW
  rw [e3] at hcon
  exact ree_numeric hq (by omega) hW hcon

end CFSG.Applications.LeanEval.FiveTransitive
