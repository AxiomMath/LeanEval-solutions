module

public import LeanEval.FiveTransitive.ExcNumeric

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.ExcNumeric

/-- **E7.** -/
theorem e7_numeric {p f n : ℕ} (hp : p.Prime) (hf : 1 ≤ f)
    (h81 : 81 ≤ n) (hn : (p ^ f) ^ 25 ≤ n)
    (hR : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ p ^ (120).factorization p *
      (((p ^ f) ^ 63 * ((p ^ f) ^ 18 - 1) * ((p ^ f) ^ 14 - 1) * ((p ^ f) ^ 12 - 1) *
          ((p ^ f) ^ 10 - 1) * ((p ^ f) ^ 8 - 1) * ((p ^ f) ^ 6 - 1) * ((p ^ f) ^ 2 - 1) /
            Nat.gcd 2 (p ^ f - 1)) /
        p ^ (((p ^ f) ^ 63 * ((p ^ f) ^ 18 - 1) * ((p ^ f) ^ 14 - 1) * ((p ^ f) ^ 12 - 1) *
          ((p ^ f) ^ 10 - 1) * ((p ^ f) ^ 8 - 1) * ((p ^ f) ^ 6 - 1) * ((p ^ f) ^ 2 - 1) /
            Nat.gcd 2 (p ^ f - 1)).factorization p) *
          (Nat.gcd 2 (p ^ f - 1) * f))) : False := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ f := ⟨_, rfl⟩
  rw [← hq] at hR hn
  have hnum : q ^ 63 * (q ^ 18 - 1) * (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 10 - 1) *
      (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1) =
      p ^ (f * 63) * ((q ^ 18 - 1) * (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 10 - 1) *
        (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1)) := by
    rw [hq, pow_mul]; ring
  rw [hnum] at hR
  have hd1 : Nat.gcd 2 (q - 1) ∣ q - 1 := Nat.gcd_dvd_right _ _
  have hdA : Nat.gcd 2 (q - 1) ∣ q ^ 18 - 1 :=
    hd1.trans (by simpa using Nat.sub_dvd_pow_sub_pow q 1 18)
  have hdM : Nat.gcd 2 (q - 1) ∣ (q ^ 18 - 1) * (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 10 - 1) *
      (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1) :=
    ((((((hdA.mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have hM : (q ^ 18 - 1) * (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 10 - 1) *
      (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1) ≤ q ^ 70 := by
    calc _ ≤ q ^ 18 * q ^ 14 * q ^ 12 * q ^ 10 * q ^ 8 * q ^ 6 * q ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.sub_le _ _))
            (Nat.sub_le _ _)) (Nat.sub_le _ _)) (Nat.sub_le _ _)) (Nat.sub_le _ _)
      _ = q ^ 70 := by ring
  have hdp : Nat.Coprime (Nat.gcd 2 (q - 1)) p := coprime_of_dvd_sub hp hq hf hd1
  have h1 := ordCompl_le_div (a := f * 63) hp hdp hdM
  have hred : (p ^ (f * 63) * ((q ^ 18 - 1) * (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 10 - 1) *
      (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1)) / Nat.gcd 2 (q - 1)) /
      p ^ (p ^ (f * 63) * ((q ^ 18 - 1) * (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 10 - 1) *
      (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1)) / Nat.gcd 2 (q - 1)).factorization p *
      (Nat.gcd 2 (q - 1) * f) ≤ q ^ 70 * f := by
    calc _ ≤ _ / Nat.gcd 2 (q - 1) * (Nat.gcd 2 (q - 1) * f) := Nat.mul_le_mul_right _ h1
      _ = f * (_ / Nat.gcd 2 (q - 1) * Nat.gcd 2 (q - 1)) := by ring
      _ = f * _ := by rw [Nat.div_mul_cancel hdM]
      _ ≤ f * q ^ 70 := Nat.mul_le_mul_left _ hM
      _ = q ^ 70 * f := by ring
  have hp2 := hp.two_le
  obtain ⟨hc8, -⟩ := c_cases hp
  have hfq : f * p ≤ q := hq ▸ fp_le hp2 hf
  have hfq' : f ≤ q := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hfq
  have hq2 : 2 ≤ q := le_trans hp2 (prime_pow_ge hp hq hf)
  have hq0 : 0 < q := by omega
  have h2 := P_ge h81
  have h3 := pow4_le hn
  have hP : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ 8 * (q ^ 70 * q) :=
    hR.trans (Nat.mul_le_mul hc8 (hred.trans (Nat.mul_le_mul_left _ hfq')))
  have := cancel_pow (q := q) (m := 71) (e := 29) (N := 100) (K1 := 130321) (K2 := 1280000) hq0
    (by norm_num) (by
      calc 130321 * q ^ 100 ≤ 130321 * n ^ 4 := Nat.mul_le_mul_left _ (by simpa using h3)
        _ ≤ 160000 * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := h2
        _ ≤ 160000 * (8 * (q ^ 70 * q)) := Nat.mul_le_mul_left _ hP
        _ = 1280000 * q ^ 71 := by ring)
  have h29 : 2 ^ 29 ≤ q ^ 29 := Nat.pow_le_pow_left hq2 29
  norm_num at h29
  omega
