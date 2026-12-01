module

public import LeanEval.FiveTransitive.ExcNumeric

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.ExcNumeric

/-- **E8.** -/
theorem e8_numeric {p f n : ℕ} (hp : p.Prime) (hf : 1 ≤ f)
    (h81 : 81 ≤ n) (hn : (p ^ f) ^ 45 ≤ n)
    (hR : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ p ^ (120).factorization p *
      (((p ^ f) ^ 120 * ((p ^ f) ^ 30 - 1) * ((p ^ f) ^ 24 - 1) * ((p ^ f) ^ 20 - 1) *
          ((p ^ f) ^ 18 - 1) * ((p ^ f) ^ 14 - 1) * ((p ^ f) ^ 12 - 1) * ((p ^ f) ^ 8 - 1) *
          ((p ^ f) ^ 2 - 1)) /
        p ^ (((p ^ f) ^ 120 * ((p ^ f) ^ 30 - 1) * ((p ^ f) ^ 24 - 1) * ((p ^ f) ^ 20 - 1) *
          ((p ^ f) ^ 18 - 1) * ((p ^ f) ^ 14 - 1) * ((p ^ f) ^ 12 - 1) * ((p ^ f) ^ 8 - 1) *
          ((p ^ f) ^ 2 - 1)).factorization p) * f)) : False := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ f := ⟨_, rfl⟩
  rw [← hq] at hR hn
  have hnum : q ^ 120 * (q ^ 30 - 1) * (q ^ 24 - 1) * (q ^ 20 - 1) * (q ^ 18 - 1) *
      (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 2 - 1) =
      p ^ (f * 120) * ((q ^ 30 - 1) * (q ^ 24 - 1) * (q ^ 20 - 1) * (q ^ 18 - 1) *
        (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 2 - 1)) := by
    rw [hq, pow_mul]; ring
  rw [hnum] at hR
  have hM : (q ^ 30 - 1) * (q ^ 24 - 1) * (q ^ 20 - 1) * (q ^ 18 - 1) *
      (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 2 - 1) ≤ q ^ 128 := by
    calc _ ≤ q ^ 30 * q ^ 24 * q ^ 20 * q ^ 18 * q ^ 14 * q ^ 12 * q ^ 8 * q ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.sub_le _ _))
            (Nat.sub_le _ _)) (Nat.sub_le _ _)) (Nat.sub_le _ _)) (Nat.sub_le _ _))
            (Nat.sub_le _ _)
      _ = q ^ 128 := by ring
  have h1 := ordCompl_le (a := f * 120)
    (M := (q ^ 30 - 1) * (q ^ 24 - 1) * (q ^ 20 - 1) * (q ^ 18 - 1) * (q ^ 14 - 1) *
      (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 2 - 1))
    (L := p ^ (f * 120) * ((q ^ 30 - 1) * (q ^ 24 - 1) * (q ^ 20 - 1) * (q ^ 18 - 1) *
      (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 2 - 1))) hp rfl
  have hp2 := hp.two_le
  obtain ⟨hc8, -⟩ := c_cases hp
  have hfq : f * p ≤ q := hq ▸ fp_le hp2 hf
  have hfq' : f ≤ q := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hfq
  have hq2 : 2 ≤ q := le_trans hp2 (prime_pow_ge hp hq hf)
  have hq0 : 0 < q := by omega
  have h2 := P_ge h81
  have h3 := pow4_le hn
  have hP : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ 8 * (q ^ 128 * q) :=
    hR.trans (Nat.mul_le_mul hc8 (Nat.mul_le_mul (h1.trans hM) hfq'))
  have := cancel_pow (q := q) (m := 129) (e := 51) (N := 180) (K1 := 130321) (K2 := 1280000) hq0
    (by norm_num) (by
      calc 130321 * q ^ 180 ≤ 130321 * n ^ 4 := Nat.mul_le_mul_left _ (by simpa using h3)
        _ ≤ 160000 * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := h2
        _ ≤ 160000 * (8 * (q ^ 128 * q)) := Nat.mul_le_mul_left _ hP
        _ = 1280000 * q ^ 129 := by ring)
  have h51 : 2 ^ 51 ≤ q ^ 51 := Nat.pow_le_pow_left hq2 51
  norm_num at h51
  omega
