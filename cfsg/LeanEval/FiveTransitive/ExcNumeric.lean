module

public import LeanEval.FiveTransitive.PPrime
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.ExcNumeric

/-- `(n-1)(n-2)(n-3)(n-4) ≥ (19/20)^4 n^4` for `n ≥ 81`. -/
theorem P_ge {n : ℕ} (hn : 81 ≤ n) :
    130321 * n ^ 4 ≤ 160000 * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h1 : 19 * (m + 4) ≤ 20 * m := by omega
  have h2 : (19 * (m + 4)) ^ 4 ≤ (20 * m) ^ 4 := Nat.pow_le_pow_left h1 4
  have e1 : m + 4 - 1 = m + 3 := by omega
  have e2 : m + 4 - 2 = m + 2 := by omega
  have e3 : m + 4 - 3 = m + 1 := by omega
  have e4 : m + 4 - 4 = m := by omega
  rw [e1, e2, e3, e4]
  have h3 : m ^ 4 ≤ (m + 3) * (m + 2) * (m + 1) * m := by
    have : m ^ 4 = m * m * m * m := by ring
    rw [this]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
      le_rfl
  calc 130321 * (m + 4) ^ 4 = (19 * (m + 4)) ^ 4 := by ring
    _ ≤ (20 * m) ^ 4 := h2
    _ = 160000 * m ^ 4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h3

/-- The `p′`-part of `p^a * M` is at most `M`. -/
theorem ordCompl_le {p a M L : ℕ} (hp : p.Prime) (hL : L = p ^ a * M) :
    L / p ^ L.factorization p ≤ M := by
  rcases Nat.eq_zero_or_pos L with h0 | hpos
  · simp [h0]
  · have hdvd : p ^ a ∣ L := ⟨M, hL⟩
    have ha : a ≤ L.factorization p := (hp.pow_dvd_iff_le_factorization hpos.ne').1 hdvd
    calc L / p ^ L.factorization p ≤ L / p ^ a :=
          Nat.div_le_div_left (Nat.pow_le_pow_right hp.pos ha) (by have := hp.pos; positivity)
      _ = M := by rw [hL]; exact Nat.mul_div_cancel_left _ (by have := hp.pos; positivity)

/-- Same with a divisor `d` coprime to `p` dividing `M`. -/
theorem ordCompl_le_div {p a M d : ℕ} (hp : p.Prime) (hd : Nat.Coprime d p) (hdM : d ∣ M) :
    (p ^ a * M / d) / p ^ (p ^ a * M / d).factorization p ≤ M / d := by
  rw [Nat.mul_div_assoc _ hdM]
  exact ordCompl_le hp rfl

theorem p_dvd_120 {p : ℕ} (hp : p.Prime) (h : p ∣ 120) : p = 2 ∨ p = 3 ∨ p = 5 := by
  have : p ≤ 120 := Nat.le_of_dvd (by norm_num) h
  interval_cases p <;> first | omega | (norm_num at hp)

/-- `p^{v_p 120}` is at most `8`, and at most `p` when `p` is odd. -/
theorem c_cases {p : ℕ} (hp : p.Prime) :
    p ^ (120).factorization p ≤ 8 ∧ (p ≠ 2 → p ^ (120).factorization p ≤ p) := by
  have hd : p ^ (120).factorization p ∣ 120 := Nat.ordProj_dvd 120 p
  by_cases h : p ∣ 120
  · rcases p_dvd_120 hp h with rfl | rfl | rfl
    · have hv : 2 ^ (120).factorization 2 < 2 ^ 7 := by
        have := Nat.le_of_dvd (by norm_num) hd
        omega
      have hv' : (120).factorization 2 < 7 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hv
      refine ⟨?_, fun h => absurd rfl h⟩
      generalize (120).factorization 2 = v at hd hv'
      interval_cases v <;> first | omega | (exfalso; norm_num at hd)
    · have hv : 3 ^ (120).factorization 3 < 3 ^ 5 := by
        have := Nat.le_of_dvd (by norm_num) hd
        omega
      have hv' : (120).factorization 3 < 5 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hv
      generalize (120).factorization 3 = v at hd hv'
      interval_cases v <;> first | (constructor <;> intros <;> norm_num; done) | (exfalso; norm_num at hd)
    · have hv : 5 ^ (120).factorization 5 < 5 ^ 4 := by
        have := Nat.le_of_dvd (by norm_num) hd
        omega
      have hv' : (120).factorization 5 < 4 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hv
      generalize (120).factorization 5 = v at hd hv'
      interval_cases v <;> first | (constructor <;> intros <;> norm_num; done) | (exfalso; norm_num at hd)
  · rw [Nat.factorization_eq_zero_of_not_dvd h]
    have := hp.two_le
    exact ⟨by norm_num, fun _ => by simpa using hp.one_lt.le⟩

theorem fp_le {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f) : f * p ≤ p ^ f := by
  induction f, hf using Nat.le_induction with
  | base => simp
  | succ f hf ih =>
    have h1 : p ≤ p ^ f := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
    calc (f + 1) * p = f * p + p := by ring
      _ ≤ p ^ f + p ^ f := Nat.add_le_add ih h1
      _ = 2 * p ^ f := by ring
      _ ≤ p * p ^ f := Nat.mul_le_mul_right _ hp
      _ = p ^ (f + 1) := by ring

theorem cancel_pow {q m e N K1 K2 : ℕ} (hq : 0 < q) (hN : m + e = N)
    (h : K1 * q ^ N ≤ K2 * q ^ m) : K1 * q ^ e ≤ K2 := by
  subst hN
  have h' : (K1 * q ^ e) * q ^ m ≤ K2 * q ^ m := by
    calc _ = K1 * q ^ (m + e) := by ring
      _ ≤ _ := h
  exact Nat.le_of_mul_le_mul_right h' (by positivity)

/-- `q ^ (k*4) ≤ n ^ 4` from `q ^ k ≤ n`. -/
theorem pow4_le {q k n : ℕ} (hn : q ^ k ≤ n) : q ^ (k * 4) ≤ n ^ 4 := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hn 4

theorem sub_one_mul_le {a b : ℕ} (x y : ℕ) (hx : x ≤ a) (hy : y ≤ b) : x * y ≤ a * b :=
  Nat.mul_le_mul hx hy

/-- **G2.** -/
theorem g2_numeric {p f n : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hf : 1 ≤ f) (h81 : 81 ≤ n)
    (hn : (p ^ f) ^ 3 ≤ n)
    (hR : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ p ^ (120).factorization p *
      (((p ^ f) ^ 6 * ((p ^ f) ^ 6 - 1) * ((p ^ f) ^ 2 - 1)) /
        p ^ (((p ^ f) ^ 6 * ((p ^ f) ^ 6 - 1) * ((p ^ f) ^ 2 - 1)).factorization p) *
          (f * (if p = 3 then 2 else 1)))) : False := by
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hc := (c_cases hp).2 hodd
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ f := ⟨_, rfl⟩
  rw [← hq] at hR hn
  have hfq : f * p ≤ q := hq ▸ fp_le hp2 hf
  have hpq : p ≤ q := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
      _ = q := hq.symm
  have hL : q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1) = p ^ (f * 6) * ((q ^ 6 - 1) * (q ^ 2 - 1)) := by
    rw [hq, pow_mul]; ring
  have h1 := ordCompl_le hp hL
  have hX : (q ^ 6 - 1) * (q ^ 2 - 1) ≤ q ^ 8 := by
    calc (q ^ 6 - 1) * (q ^ 2 - 1) ≤ q ^ 6 * q ^ 2 :=
          Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      _ = q ^ 8 := by ring
  have hi : (if p = 3 then 2 else 1) ≤ 2 := by split_ifs <;> norm_num
  have hP : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ 2 * q ^ 9 := by
    refine hR.trans ?_
    calc _ ≤ p * (q ^ 8 * (f * 2)) :=
          Nat.mul_le_mul hc (Nat.mul_le_mul (h1.trans hX) (Nat.mul_le_mul_left _ hi))
      _ = (f * p) * (2 * q ^ 8) := by ring
      _ ≤ q * (2 * q ^ 8) := Nat.mul_le_mul_right _ hfq
      _ = 2 * q ^ 9 := by ring
  have h2 := P_ge h81
  have h3 := pow4_le hn
  have hq0 : 0 < q := by omega
  have := cancel_pow (q := q) (m := 9) (e := 3) (N := 12) (K1 := 130321) (K2 := 320000) hq0
    (by norm_num) (by
      calc 130321 * q ^ 12 ≤ 130321 * n ^ 4 := Nat.mul_le_mul_left _ h3
        _ ≤ 160000 * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := h2
        _ ≤ 160000 * (2 * q ^ 9) := Nat.mul_le_mul_left _ hP
        _ = 320000 * q ^ 9 := by ring)
  have h27 : 3 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

/-- **G2, `p = 2`.** -/
theorem g2_numeric_two {f n : ℕ} (hf : 1 ≤ f) (h81 : 81 ≤ n)
    (hn : (2 ^ f) ^ 3 ≤ n)
    (hR : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ 2 ^ (120).factorization 2 *
      (((2 ^ f) ^ 6 * ((2 ^ f) ^ 6 - 1) * ((2 ^ f) ^ 2 - 1)) /
        2 ^ (((2 ^ f) ^ 6 * ((2 ^ f) ^ 6 - 1) * ((2 ^ f) ^ 2 - 1)).factorization 2) *
          (f * (if 2 = 3 then 2 else 1)))) : False := by
  have hp : (2 : ℕ).Prime := Nat.prime_two
  have hc := (c_cases hp).1
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ f := ⟨_, rfl⟩
  rw [← hq] at hR hn
  have hfq : f * 2 ≤ q := hq ▸ fp_le (le_refl 2) hf
  have hq2 : 2 ≤ q := by omega
  have hL : q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1) = 2 ^ (f * 6) * ((q ^ 6 - 1) * (q ^ 2 - 1)) := by
    rw [hq, pow_mul]; ring
  have h1 := ordCompl_le hp hL
  have hX : (q ^ 6 - 1) * (q ^ 2 - 1) ≤ q ^ 8 := by
    calc (q ^ 6 - 1) * (q ^ 2 - 1) ≤ q ^ 6 * q ^ 2 :=
          Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      _ = q ^ 8 := by ring
  have hP : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ 4 * q ^ 9 := by
    refine hR.trans ?_
    calc _ ≤ 8 * (q ^ 8 * (f * 1)) :=
          Nat.mul_le_mul hc (Nat.mul_le_mul (h1.trans hX) (by simp))
      _ = 4 * q ^ 8 * (f * 2) := by ring
      _ ≤ 4 * q ^ 8 * q := Nat.mul_le_mul_left _ hfq
      _ = 4 * q ^ 9 := by ring
  have h2 := P_ge h81
  have h3 := pow4_le hn
  have hq0 : 0 < q := by omega
  have := cancel_pow (q := q) (m := 9) (e := 3) (N := 12) (K1 := 130321) (K2 := 640000) hq0
    (by norm_num) (by
      calc 130321 * q ^ 12 ≤ 130321 * n ^ 4 := Nat.mul_le_mul_left _ h3
        _ ≤ 160000 * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := h2
        _ ≤ 160000 * (4 * q ^ 9) := Nat.mul_le_mul_left _ hP
        _ = 640000 * q ^ 9 := by ring)
  have h8 : 2 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq2 3
  omega

theorem add_one_mul_sub_le {u v : ℕ} (hv : v ≤ u) (h1 : 1 ≤ v) : (u + 1) * (v - 1) ≤ u * v := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  calc (u + 1) * w = u * w + w := by ring
    _ ≤ u * w + u := Nat.add_le_add_left (by omega) _
    _ = u * (w + 1) := by ring

theorem cube_aux (x : ℕ) (hx : 1 ≤ x) : (x ^ 4 + x ^ 2 + 1) * (x - 1) ≤ x ^ 5 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  calc ((y + 1) ^ 4 + (y + 1) ^ 2 + 1) * y
      ≤ ((y + 1) ^ 4 + (y + 1) ^ 2 + 1) * y + (y ^ 4 + 3 * y ^ 3 + 4 * y ^ 2 + 2 * y + 1) :=
        Nat.le_add_right _ _
    _ = (y + 1) ^ 5 := by ring

theorem prime_pow_ge {p f q : ℕ} (hp : p.Prime) (hq : q = p ^ f) (hf : 1 ≤ f) : p ≤ q := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
    _ = q := hq.symm

/-- **F4.** -/
theorem f4_numeric {p f n : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (h81 : 81 ≤ n)
    (hn : (p ^ f) ^ 8 ≤ n)
    (hR : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ p ^ (120).factorization p *
      (((p ^ f) ^ 24 * ((p ^ f) ^ 12 - 1) * ((p ^ f) ^ 8 - 1) * ((p ^ f) ^ 6 - 1) *
          ((p ^ f) ^ 2 - 1)) /
        p ^ (((p ^ f) ^ 24 * ((p ^ f) ^ 12 - 1) * ((p ^ f) ^ 8 - 1) * ((p ^ f) ^ 6 - 1) *
          ((p ^ f) ^ 2 - 1)).factorization p) *
          (f * (if p = 2 then 2 else 1)))) : False := by
  have hp2 := hp.two_le
  obtain ⟨hc8, hcp⟩ := c_cases hp
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ f := ⟨_, rfl⟩
  rw [← hq] at hR hn
  have hfq : f * p ≤ q := hq ▸ fp_le hp2 hf
  have hpq : p ≤ q := prime_pow_ge hp hq hf
  have hL : q ^ 24 * (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1) =
      p ^ (f * 24) * ((q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1)) := by
    rw [hq, pow_mul]; ring
  rw [hL] at hR
  have h1 := ordCompl_le hp (a := f * 24) (M := (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1)) rfl
  have hX : (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1) ≤ q ^ 28 := by
    calc _ ≤ q ^ 12 * q ^ 8 * q ^ 6 * q ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
            (Nat.sub_le _ _)) (Nat.sub_le _ _)
      _ = q ^ 28 := by ring
  have h2 := P_ge h81
  have h3 := pow4_le hn
  have hq0 : 0 < q := by omega
  by_cases h2' : p = 2
  · subst h2'
    rw [if_pos rfl] at hR
    have hPb : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤
        8 * (((q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1)) * (f * 2)) :=
      hR.trans (Nat.mul_le_mul hc8 (Nat.mul_le_mul_right _ h1))
    rcases (by omega : f = 1 ∨ 2 ≤ f) with rfl | hf2
    · have hq' : q = 2 := by simpa using hq
      subst hq'
      have : 130321 * 2 ^ (8 * 4) ≤ 160000 * (8 * (((2 ^ 12 - 1) * (2 ^ 8 - 1) * (2 ^ 6 - 1) *
          (2 ^ 2 - 1)) * (1 * 2))) :=
        calc 130321 * 2 ^ (8 * 4) ≤ 130321 * n ^ 4 := Nat.mul_le_mul_left _ h3
          _ ≤ _ := h2
          _ ≤ _ := Nat.mul_le_mul_left _ hPb
      norm_num at this
    · have h4 : 2 ^ 2 ≤ q := hq ▸ Nat.pow_le_pow_right (by norm_num) hf2
      have := cancel_pow (q := q) (m := 29) (e := 3) (N := 32) (K1 := 130321) (K2 := 1280000) hq0
        (by norm_num) (by
          calc 130321 * q ^ 32 ≤ 130321 * n ^ 4 := Nat.mul_le_mul_left _ (by simpa using h3)
            _ ≤ 160000 * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := h2
            _ ≤ 160000 * (8 * (q ^ 28 * (f * 2))) :=
                Nat.mul_le_mul_left _ (hPb.trans (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul_right _ hX)))
            _ = 160000 * 8 * ((f * 2) * q ^ 28) := by ring
            _ ≤ 160000 * 8 * (q * q ^ 28) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfq)
            _ = 1280000 * q ^ 29 := by ring)
      have h27 : 4 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
  · rw [if_neg h2'] at hR
    have hc := hcp h2'
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hPb : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ q ^ 29 := by
      refine hR.trans ?_
      calc _ ≤ p * (q ^ 28 * (f * 1)) :=
            Nat.mul_le_mul hc (Nat.mul_le_mul (h1.trans hX) le_rfl)
        _ = (f * p) * q ^ 28 := by ring
        _ ≤ q * q ^ 28 := Nat.mul_le_mul_right _ hfq
        _ = q ^ 29 := by ring
    have := cancel_pow (q := q) (m := 29) (e := 3) (N := 32) (K1 := 130321) (K2 := 160000) hq0
      (by norm_num) (by
        calc 130321 * q ^ 32 ≤ 130321 * n ^ 4 := Nat.mul_le_mul_left _ (by simpa using h3)
          _ ≤ 160000 * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := h2
          _ ≤ 160000 * q ^ 29 := Nat.mul_le_mul_left _ hPb)
    have h27 : 3 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega

/-- **Triality `³D₄`.** -/
theorem trialityD4_numeric {p f n : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (h81 : 81 ≤ n)
    (hn : (p ^ f) ^ 5 ≤ n)
    (hR : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ p ^ (120).factorization p *
      (((p ^ f) ^ 12 * ((p ^ f) ^ 8 + (p ^ f) ^ 4 + 1) * ((p ^ f) ^ 6 - 1) *
          ((p ^ f) ^ 2 - 1)) /
        p ^ (((p ^ f) ^ 12 * ((p ^ f) ^ 8 + (p ^ f) ^ 4 + 1) * ((p ^ f) ^ 6 - 1) *
          ((p ^ f) ^ 2 - 1)).factorization p) * (3 * f))) : False := by
  have hp2 := hp.two_le
  obtain ⟨hc8, hcp⟩ := c_cases hp
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ f := ⟨_, rfl⟩
  rw [← hq] at hR hn
  have hfq : f * p ≤ q := hq ▸ fp_le hp2 hf
  have hpq : p ≤ q := prime_pow_ge hp hq hf
  have hL : q ^ 12 * (q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1) =
      p ^ (f * 12) * ((q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1)) := by
    rw [hq, pow_mul]; ring
  rw [hL] at hR
  have h1 := ordCompl_le hp (a := f * 12) (M := (q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1)) rfl
  have hq0 : 0 < q := by omega
  have hX : (q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1) ≤ q ^ 16 := by
    have e1 : (q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1) =
        ((q ^ 2) ^ 4 + (q ^ 2) ^ 2 + 1) * (q ^ 2 - 1) * (q ^ 6 - 1) := by ring
    rw [e1]
    calc _ ≤ (q ^ 2) ^ 5 * q ^ 6 :=
          Nat.mul_le_mul (cube_aux (q ^ 2) (Nat.one_le_pow _ _ hq0)) (Nat.sub_le _ _)
      _ = q ^ 16 := by ring
  have h2 := P_ge h81
  have h3 := pow4_le hn
  by_cases h2' : p = 2
  · subst h2'
    have hPb : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤
        8 * (((q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1)) * (3 * f)) :=
      hR.trans (Nat.mul_le_mul hc8 (Nat.mul_le_mul_right _ h1))
    rcases (by omega : f = 1 ∨ 2 ≤ f) with rfl | hf2
    · have hq' : q = 2 := by simpa using hq
      subst hq'
      have : 130321 * 81 ^ 4 ≤ 160000 * (8 * (((2 ^ 8 + 2 ^ 4 + 1) * (2 ^ 6 - 1) *
          (2 ^ 2 - 1)) * (3 * 1))) :=
        calc 130321 * 81 ^ 4 ≤ 130321 * n ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h81 4)
          _ ≤ _ := h2
          _ ≤ _ := Nat.mul_le_mul_left _ hPb
      norm_num at this
    · have h4 : 2 ^ 2 ≤ q := hq ▸ Nat.pow_le_pow_right (by norm_num) hf2
      have := cancel_pow (q := q) (m := 17) (e := 3) (N := 20) (K1 := 130321) (K2 := 1920000) hq0
        (by norm_num) (by
          calc 130321 * q ^ 20 ≤ 130321 * n ^ 4 := Nat.mul_le_mul_left _ (by simpa using h3)
            _ ≤ 160000 * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := h2
            _ ≤ 160000 * (8 * (q ^ 16 * (3 * f))) :=
                Nat.mul_le_mul_left _ (hPb.trans (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul_right _ hX)))
            _ = 160000 * 12 * ((f * 2) * q ^ 16) := by ring
            _ ≤ 160000 * 12 * (q * q ^ 16) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfq)
            _ = 1920000 * q ^ 17 := by ring)
      have h27 : 4 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
  · have hc := hcp h2'
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hPb : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ 3 * q ^ 17 := by
      refine hR.trans ?_
      calc _ ≤ p * (q ^ 16 * (3 * f)) :=
            Nat.mul_le_mul hc (Nat.mul_le_mul (h1.trans hX) le_rfl)
        _ = 3 * ((f * p) * q ^ 16) := by ring
        _ ≤ 3 * (q * q ^ 16) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfq)
        _ = 3 * q ^ 17 := by ring
    have := cancel_pow (q := q) (m := 17) (e := 3) (N := 20) (K1 := 130321) (K2 := 480000) hq0
      (by norm_num) (by
        calc 130321 * q ^ 20 ≤ 130321 * n ^ 4 := Nat.mul_le_mul_left _ (by simpa using h3)
          _ ≤ 160000 * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := h2
          _ ≤ 160000 * (3 * q ^ 17) := Nat.mul_le_mul_left _ hPb
          _ = 480000 * q ^ 17 := by ring)
    have h27 : 3 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega

theorem e6_reduce {p a M d f q c P : ℕ} (hp : p.Prime) (hd : Nat.Coprime d p) (hdM : d ∣ M)
    (hM : M ≤ q ^ 42)
    (hR : P ≤ c * ((p ^ a * M / d) / p ^ (p ^ a * M / d).factorization p * (2 * d * f))) :
    P ≤ c * (2 * f * q ^ 42) := by
  have h1 := ordCompl_le_div (a := a) hp hd hdM
  refine hR.trans (Nat.mul_le_mul_left _ ?_)
  calc _ ≤ M / d * (2 * d * f) := Nat.mul_le_mul_right _ h1
    _ = 2 * f * (M / d * d) := by ring
    _ = 2 * f * M := by rw [Nat.div_mul_cancel hdM]
    _ ≤ _ := Nat.mul_le_mul_left _ hM

/-- Shared finishing step of the `E₆` / `²E₆` bounds. -/
theorem e6_finish {p f n q : ℕ} (hp : p.Prime) (hq : q = p ^ f) (hf : 1 ≤ f)
    (hq2 : p ≠ 2 ∨ 3 ≤ f) (h81 : 81 ≤ n) (hn : q ^ 11 ≤ n)
    (hP : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤
      p ^ (120).factorization p * (2 * f * q ^ 42)) : False := by
  have hp2 := hp.two_le
  obtain ⟨hc8, hcp⟩ := c_cases hp
  have hfq : f * p ≤ q := hq ▸ fp_le hp2 hf
  have hpq : p ≤ q := prime_pow_ge hp hq hf
  have hq0 : 0 < q := by omega
  have h2 := P_ge h81
  have h3 := pow4_le hn
  by_cases h2' : p = 2
  · subst h2'
    have h3f : 3 ≤ f := hq2.resolve_left (by simp)
    have hq8 : 2 ^ 3 ≤ q := hq ▸ Nat.pow_le_pow_right (by norm_num) h3f
    rcases (by omega : f = 3 ∨ 4 ≤ f) with rfl | hf4
    · have hq' : q = 8 := by simpa using hq
      subst hq'
      have := cancel_pow (q := 8) (m := 42) (e := 2) (N := 44) (K1 := 130321) (K2 := 7680000)
        (by norm_num) (by norm_num) (by
          calc 130321 * 8 ^ 44 ≤ 130321 * n ^ 4 := Nat.mul_le_mul_left _ (by simpa using h3)
            _ ≤ 160000 * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := h2
            _ ≤ 160000 * (8 * (2 * 3 * 8 ^ 42)) :=
                Nat.mul_le_mul_left _ (hP.trans (Nat.mul_le_mul_right _ hc8))
            _ = 7680000 * 8 ^ 42 := by ring)
      norm_num at this
    · have h16 : 2 ^ 4 ≤ q := hq ▸ Nat.pow_le_pow_right (by norm_num) hf4
      have := cancel_pow (q := q) (m := 43) (e := 1) (N := 44) (K1 := 130321) (K2 := 1280000) hq0
        (by norm_num) (by
          calc 130321 * q ^ 44 ≤ 130321 * n ^ 4 := Nat.mul_le_mul_left _ (by simpa using h3)
            _ ≤ 160000 * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := h2
            _ ≤ 160000 * (8 * (2 * f * q ^ 42)) :=
                Nat.mul_le_mul_left _ (hP.trans (Nat.mul_le_mul_right _ hc8))
            _ = 160000 * 8 * ((f * 2) * q ^ 42) := by ring
            _ ≤ 160000 * 8 * (q * q ^ 42) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfq)
            _ = 1280000 * q ^ 43 := by ring)
      simp only [pow_one] at this
      omega
  · have hc := hcp h2'
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have := cancel_pow (q := q) (m := 43) (e := 1) (N := 44) (K1 := 130321) (K2 := 320000) hq0
      (by norm_num) (by
        calc 130321 * q ^ 44 ≤ 130321 * n ^ 4 := Nat.mul_le_mul_left _ (by simpa using h3)
          _ ≤ 160000 * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := h2
          _ ≤ 160000 * (p * (2 * f * q ^ 42)) :=
              Nat.mul_le_mul_left _ (hP.trans (Nat.mul_le_mul_right _ hc))
          _ = 320000 * ((f * p) * q ^ 42) := by ring
          _ ≤ 320000 * (q * q ^ 42) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfq)
          _ = 320000 * q ^ 43 := by ring)
    simp only [pow_one] at this
    omega

theorem coprime_of_dvd_sub {p f q d : ℕ} (hp : p.Prime) (hq : q = p ^ f) (hf : 1 ≤ f)
    (hd : d ∣ q - 1) : Nat.Coprime d p := by
  have hpq : p ∣ q := hq ▸ dvd_pow_self p (by omega)
  have hq1 : 1 ≤ q := by have := hp.pos; rw [hq]; exact Nat.one_le_pow _ _ this
  refine (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_))
  have h1 : p ∣ q - 1 := h.trans hd
  have h2 : p ∣ (q - 1) + 1 := by rwa [Nat.sub_add_cancel hq1]
  exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 h2))

theorem coprime_of_dvd_add {p f q d : ℕ} (hp : p.Prime) (hq : q = p ^ f) (hf : 1 ≤ f)
    (hd : d ∣ q + 1) : Nat.Coprime d p := by
  have hpq : p ∣ q := hq ▸ dvd_pow_self p (by omega)
  refine (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_))
  exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right hpq).1 (h.trans hd)))

/-- **E6.** -/
theorem e6_numeric {p f n : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (hq2 : p ≠ 2 ∨ 3 ≤ f)
    (h81 : 81 ≤ n) (hn : (p ^ f) ^ 11 ≤ n)
    (hR : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ p ^ (120).factorization p *
      (((p ^ f) ^ 36 * ((p ^ f) ^ 12 - 1) * ((p ^ f) ^ 9 - 1) * ((p ^ f) ^ 8 - 1) *
          ((p ^ f) ^ 6 - 1) * ((p ^ f) ^ 5 - 1) * ((p ^ f) ^ 2 - 1) /
            Nat.gcd 3 (p ^ f - 1)) /
        p ^ (((p ^ f) ^ 36 * ((p ^ f) ^ 12 - 1) * ((p ^ f) ^ 9 - 1) * ((p ^ f) ^ 8 - 1) *
          ((p ^ f) ^ 6 - 1) * ((p ^ f) ^ 5 - 1) * ((p ^ f) ^ 2 - 1) /
            Nat.gcd 3 (p ^ f - 1)).factorization p) *
          (2 * Nat.gcd 3 (p ^ f - 1) * f))) : False := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ f := ⟨_, rfl⟩
  rw [← hq] at hR hn
  have hnum : q ^ 36 * (q ^ 12 - 1) * (q ^ 9 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 - 1) *
      (q ^ 2 - 1) = p ^ (f * 36) * ((q ^ 12 - 1) * (q ^ 9 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) *
        (q ^ 5 - 1) * (q ^ 2 - 1)) := by
    rw [hq, pow_mul]; ring
  rw [hnum] at hR
  have hd1 : Nat.gcd 3 (q - 1) ∣ q - 1 := Nat.gcd_dvd_right _ _
  have hdA : Nat.gcd 3 (q - 1) ∣ q ^ 12 - 1 :=
    hd1.trans (by simpa using Nat.sub_dvd_pow_sub_pow q 1 12)
  have hdM : Nat.gcd 3 (q - 1) ∣ (q ^ 12 - 1) * (q ^ 9 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) *
      (q ^ 5 - 1) * (q ^ 2 - 1) :=
    (((((hdA.mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have hM : (q ^ 12 - 1) * (q ^ 9 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 - 1) *
      (q ^ 2 - 1) ≤ q ^ 42 := by
    calc _ ≤ q ^ 12 * q ^ 9 * q ^ 8 * q ^ 6 * q ^ 5 * q ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.sub_le _ _)) (Nat.sub_le _ _))
            (Nat.sub_le _ _)) (Nat.sub_le _ _)
      _ = q ^ 42 := by ring
  exact e6_finish hp hq hf hq2 h81 hn
    (e6_reduce hp (coprime_of_dvd_sub hp hq hf hd1) hdM hM hR)

/-- **²E6.** -/
theorem twistedE6_numeric {p f n : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (hq2 : p ≠ 2 ∨ 3 ≤ f)
    (h81 : 81 ≤ n) (hn : (p ^ f) ^ 11 ≤ n)
    (hR : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ p ^ (120).factorization p *
      (((p ^ f) ^ 36 * ((p ^ f) ^ 12 - 1) * ((p ^ f) ^ 9 + 1) * ((p ^ f) ^ 8 - 1) *
          ((p ^ f) ^ 6 - 1) * ((p ^ f) ^ 5 + 1) * ((p ^ f) ^ 2 - 1) /
            Nat.gcd 3 (p ^ f + 1)) /
        p ^ (((p ^ f) ^ 36 * ((p ^ f) ^ 12 - 1) * ((p ^ f) ^ 9 + 1) * ((p ^ f) ^ 8 - 1) *
          ((p ^ f) ^ 6 - 1) * ((p ^ f) ^ 5 + 1) * ((p ^ f) ^ 2 - 1) /
            Nat.gcd 3 (p ^ f + 1)).factorization p) *
          (2 * Nat.gcd 3 (p ^ f + 1) * f))) : False := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ f := ⟨_, rfl⟩
  rw [← hq] at hR hn
  have hnum : q ^ 36 * (q ^ 12 - 1) * (q ^ 9 + 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 + 1) *
      (q ^ 2 - 1) = p ^ (f * 36) * ((q ^ 12 - 1) * (q ^ 9 + 1) * (q ^ 8 - 1) * (q ^ 6 - 1) *
        (q ^ 5 + 1) * (q ^ 2 - 1)) := by
    rw [hq, pow_mul]; ring
  rw [hnum] at hR
  have hd1 : Nat.gcd 3 (q + 1) ∣ q + 1 := Nat.gcd_dvd_right _ _
  have hdB : Nat.gcd 3 (q + 1) ∣ q ^ 9 + 1 :=
    hd1.trans (by simpa using Odd.nat_add_dvd_pow_add_pow q 1 (by decide : Odd 9))
  have hdM : Nat.gcd 3 (q + 1) ∣ (q ^ 12 - 1) * (q ^ 9 + 1) * (q ^ 8 - 1) * (q ^ 6 - 1) *
      (q ^ 5 + 1) * (q ^ 2 - 1) :=
    ((((((hdB.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _))
  have hq0 : 0 < q := by
    have := hp.pos; rw [hq]; positivity
  have hq1 : 1 ≤ q := hq0
  have hM : (q ^ 12 - 1) * (q ^ 9 + 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 + 1) *
      (q ^ 2 - 1) ≤ q ^ 42 := by
    have e1 : (q ^ 12 - 1) * (q ^ 9 + 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 + 1) *
        (q ^ 2 - 1) = ((q ^ 12 - 1) * (q ^ 8 - 1)) * ((q ^ 9 + 1) * (q ^ 6 - 1)) *
          ((q ^ 5 + 1) * (q ^ 2 - 1)) := by ring
    rw [e1]
    have a1 : (q ^ 9 + 1) * (q ^ 6 - 1) ≤ q ^ 15 :=
      (add_one_mul_sub_le (Nat.pow_le_pow_right hq0 (by norm_num))
        (Nat.one_le_pow _ _ hq0)).trans (by rw [← pow_add])
    have a2 : (q ^ 5 + 1) * (q ^ 2 - 1) ≤ q ^ 7 :=
      (add_one_mul_sub_le (Nat.pow_le_pow_right hq0 (by norm_num))
        (Nat.one_le_pow _ _ hq0)).trans (by rw [← pow_add])
    have a3 : (q ^ 12 - 1) * (q ^ 8 - 1) ≤ q ^ 20 :=
      (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans (by rw [← pow_add])
    calc _ ≤ q ^ 20 * q ^ 15 * q ^ 7 := Nat.mul_le_mul (Nat.mul_le_mul a3 a1) a2
      _ = q ^ 42 := by ring
  exact e6_finish hp hq hf hq2 h81 hn
    (e6_reduce hp (coprime_of_dvd_add hp hq hf hd1) hdM hM hR)


end CFSG.Applications.LeanEval.FiveTransitive.ExcNumeric
