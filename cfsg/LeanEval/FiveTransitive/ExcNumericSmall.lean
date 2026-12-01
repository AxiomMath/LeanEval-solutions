module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.GCD

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.ExcNumericSmall

/-- Product of prime powers. -/
def pprod : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, k) :: t => p ^ k * pprod t

/-- Depth-first check: every divisor `m * z` of `pprod l` that is at most `B` and at least `lo`
has `(m*z)_5 ∤ A`. -/
def chk (B lo A : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], m => decide (m < lo) || !(decide (m.descFactorial 5 ∣ A))
  | (p, k) :: t, m =>
    (List.range (k + 1)).all fun e => decide (B < m * p ^ e) || chk B lo A t (m * p ^ e)

theorem pprod_pos : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, x.1.Prime) → 0 < pprod l
  | [], _ => by simp [pprod]
  | (p, k) :: t, h => by
    have hp : p.Prime := h (p, k) (by simp)
    have := pprod_pos t (fun y hy => h y (by simp [hy]))
    simp only [pprod]
    have := hp.pos
    positivity

theorem chk_sound (B lo A : ℕ) : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, x.1.Prime) →
    ∀ m, chk B lo A l m = true → ∀ z, z ∣ pprod l → m * z ≤ B → lo ≤ m * z →
      ¬ (m * z).descFactorial 5 ∣ A := by
  intro l
  induction l with
  | nil =>
    intro _ m hm z hz _ hlo
    have : z = 1 := Nat.dvd_one.1 (by simpa [pprod] using hz)
    subst this
    simp only [chk, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hm
    simp only [mul_one] at hlo ⊢
    rcases hm with h | h
    · omega
    · exact h
  | cons x t ih =>
    obtain ⟨p, k⟩ := x
    intro hl m hm z hz hB hlo
    have hp : p.Prime := hl (p, k) (by simp)
    have htl : ∀ y ∈ t, y.1.Prime := fun y hy => hl y (by simp [hy])
    obtain ⟨y, w, hy, hw, rfl⟩ := Nat.dvd_mul.1 (by simpa [pprod] using hz)
    obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow hp).1 hy
    have hwpos : 0 < w := Nat.pos_of_dvd_of_pos hw (pprod_pos _ htl)
    simp only [chk, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hm
    have h1 := hm e (by omega)
    have hB' : m * p ^ e * w ≤ B := by rw [← mul_assoc] at hB; exact hB
    have hlo' : lo ≤ m * p ^ e * w := by rw [← mul_assoc] at hlo; exact hlo
    rcases h1 with h | h
    · exfalso
      have : m * p ^ e ≤ m * p ^ e * w := Nat.le_mul_of_pos_right _ hwpos
      omega
    · have := ih htl (m * p ^ e) h w hw hB' hlo'
      rw [← mul_assoc]; exact this

theorem descFactorial_five (n : ℕ) (hn : 5 ≤ n) :
    n.descFactorial 5 = n * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
  ring

/-- If `(n)_5 ∣ A`, `n ≥ lo`, no divisor `m` of `A` in `[lo, U]` has `(m)_5 ∣ A`, and
`A < (U-3)^5`, then `False`. -/
theorem window {l : List (ℕ × ℕ)} {A lo U n : ℕ} (hl : ∀ x ∈ l, x.1.Prime) (hA : pprod l = A)
    (hlo : 81 ≤ lo) (hU : A < (U - 3) ^ 5) (hn : lo ≤ n) (hd : n.descFactorial 5 ∣ A)
    (hc : chk U lo A l 1 = true) : False := by
  have h5 : 5 ≤ n := by omega
  have hApos : 0 < A := hA ▸ pprod_pos l hl
  have hdesc := descFactorial_five n h5
  have hle : n.descFactorial 5 ≤ A := Nat.le_of_dvd hApos hd
  have hpow : (n - 4) ^ 5 ≤ n.descFactorial 5 := by
    rw [hdesc]
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 4 := ⟨n - 4, by omega⟩
    have e1 : a + 4 - 1 = a + 3 := by omega
    have e2 : a + 4 - 2 = a + 2 := by omega
    have e3 : a + 4 - 3 = a + 1 := by omega
    have e4 : a + 4 - 4 = a := by omega
    rw [e1, e2, e3, e4]
    have h3 : a * a * a * a ≤ (a + 3) * (a + 2) * (a + 1) * a :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) le_rfl
    calc a ^ 5 = a * (a * a * a * a) := by ring
      _ ≤ (a + 4) * ((a + 3) * (a + 2) * (a + 1) * a) := Nat.mul_le_mul (by omega) h3
  have hnU : n - 4 < U - 3 := by
    by_contra hcon
    have : (U - 3) ^ 5 ≤ (n - 4) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    omega
  have hndvd : n ∣ A := (Dvd.intro _ hdesc.symm).trans hd
  have := chk_sound U lo A l hl 1 hc n (hA ▸ hndvd) (by omega) (by omega)
  simp only [one_mul] at this
  exact this hd

theorem no_E6_2 {n : ℕ} (hn : 2048 ≤ n) (hd : n.descFactorial 5 ∣ 429683151044011150540800) : False :=
  window (l := [(2, 37), (3, 6), (5, 2), (7, 3), (13, 1), (17, 1), (31, 1), (73, 1)]) (A := 429683151044011150540800) (lo := 2048) (U := 53292)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) hn hd
    (by decide +kernel)

theorem no_E6_4 {n : ℕ} (hn : 4194304 ≤ n) (hd : n.descFactorial 5 ∣ 342114843125370560415334476220571061866987520000) : False :=
  window (l := [(2, 74), (3, 10), (5, 4), (7, 3), (11, 1), (13, 2), (17, 2), (19, 1), (31, 1), (73, 1), (241, 1), (257, 1)]) (A := 342114843125370560415334476220571061866987520000) (lo := 4194304) (U := 3212435258)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) hn hd
    (by decide +kernel)

theorem no_T6_2 {n : ℕ} (hn : 2048 ≤ n) (hd : n.descFactorial 5 ∣ 459194878102649123635200) : False :=
  window (l := [(2, 37), (3, 10), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1)]) (A := 459194878102649123635200) (lo := 2048) (U := 54004)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) hn hd
    (by decide +kernel)

theorem no_T6_4 {n : ℕ} (hn : 4194304 ≤ n) (hd : n.descFactorial 5 ∣ 342786304590470837943587089550339934781440000000) : False :=
  window (l := [(2, 74), (3, 6), (5, 7), (7, 2), (13, 3), (17, 2), (37, 1), (41, 1), (109, 1), (241, 1), (257, 1)]) (A := 342786304590470837943587089550339934781440000000) (lo := 4194304) (U := 3213695265)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) hn hd
    (by decide +kernel)

/-- `q = 2` or `q = 4`: `(n)_5 ∣ |E6(q)| * out` is impossible for `n ≥ q^11`. -/
theorem e6_small_numeric {f n : ℕ} (hf : f = 1 ∨ f = 2) (hn : (2 ^ f) ^ 11 ≤ n)
    (hd : n.descFactorial 5 ∣ ((2 ^ f) ^ 36 * ((2 ^ f) ^ 12 - 1) * ((2 ^ f) ^ 9 - 1) * ((2 ^ f) ^ 8 - 1) * ((2 ^ f) ^ 6 - 1) * ((2 ^ f) ^ 5 - 1) * ((2 ^ f) ^ 2 - 1) / Nat.gcd 3 (2 ^ f - 1)) * (2 * Nat.gcd 3 (2 ^ f - 1) * f)) : False := by
  obtain ⟨D, hD⟩ : ∃ D, D = n.descFactorial 5 := ⟨_, rfl⟩
  rw [← hD] at hd
  rcases hf with rfl | rfl
  · norm_num at hn hd
    exact no_E6_2 hn (hD ▸ hd)
  · norm_num at hn hd
    exact no_E6_4 hn (hD ▸ hd)

/-- `q = 2` or `q = 4`: `(n)_5 ∣ |T6(q)| * out` is impossible for `n ≥ q^11`. -/
theorem twistedE6_small_numeric {f n : ℕ} (hf : f = 1 ∨ f = 2) (hn : (2 ^ f) ^ 11 ≤ n)
    (hd : n.descFactorial 5 ∣ ((2 ^ f) ^ 36 * ((2 ^ f) ^ 12 - 1) * ((2 ^ f) ^ 9 + 1) * ((2 ^ f) ^ 8 - 1) * ((2 ^ f) ^ 6 - 1) * ((2 ^ f) ^ 5 + 1) * ((2 ^ f) ^ 2 - 1) / Nat.gcd 3 (2 ^ f + 1)) * (2 * Nat.gcd 3 (2 ^ f + 1) * f)) : False := by
  obtain ⟨D, hD⟩ : ∃ D, D = n.descFactorial 5 := ⟨_, rfl⟩
  rw [← hD] at hd
  rcases hf with rfl | rfl
  · norm_num at hn hd
    exact no_T6_2 hn (hD ▸ hd)
  · norm_num at hn hd
    exact no_T6_4 hn (hD ▸ hd)

end CFSG.Applications.LeanEval.FiveTransitive.ExcNumericSmall
