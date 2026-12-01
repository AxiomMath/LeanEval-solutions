module

public import LeanEval.FiveTransitive.ExcNumeric

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.ExcNumeric

/-- **²F₄.**  An orbit of size `≥ 2 q⁴` contradicts the `p′`-bound. -/
theorem reeF4_numeric {f n : ℕ} (hf : 3 ≤ f) (h81 : 81 ≤ n)
    (hn : 2 * ((2 ^ f) ^ 4) ≤ n)
    (hR : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ 2 ^ (120).factorization 2 *
      (((2 ^ f) ^ 12 * ((2 ^ f) ^ 6 + 1) * ((2 ^ f) ^ 4 - 1) * ((2 ^ f) ^ 3 + 1) * (2 ^ f - 1)) /
        2 ^ (((2 ^ f) ^ 12 * ((2 ^ f) ^ 6 + 1) * ((2 ^ f) ^ 4 - 1) * ((2 ^ f) ^ 3 + 1) *
          (2 ^ f - 1)).factorization 2) * f)) : False := by
  have hp : Nat.Prime 2 := Nat.prime_two
  obtain ⟨hc8, -⟩ := c_cases hp
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ f := ⟨_, rfl⟩
  rw [← hq] at hR hn
  have hq8 : 8 ≤ q := by
    rw [hq]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  have hfq : f * 2 ≤ q := hq ▸ fp_le (by norm_num) (by omega)
  have hL : q ^ 12 * (q ^ 6 + 1) * (q ^ 4 - 1) * (q ^ 3 + 1) * (q - 1) =
      2 ^ (f * 12) * ((q ^ 6 + 1) * (q ^ 4 - 1) * (q ^ 3 + 1) * (q - 1)) := by
    rw [hq, pow_mul]; ring
  have h1 := ordCompl_le hp hL
  have hX : (q ^ 6 + 1) * (q ^ 4 - 1) * (q ^ 3 + 1) * (q - 1) ≤ 4 * q ^ 14 := by
    have a1 : q ^ 6 + 1 ≤ 2 * q ^ 6 := by nlinarith [Nat.one_le_pow 6 q (by omega)]
    have a3 : q ^ 3 + 1 ≤ 2 * q ^ 3 := by nlinarith [Nat.one_le_pow 3 q (by omega)]
    calc (q ^ 6 + 1) * (q ^ 4 - 1) * (q ^ 3 + 1) * (q - 1)
        ≤ (2 * q ^ 6) * q ^ 4 * (2 * q ^ 3) * q :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a1 (Nat.sub_le _ _)) a3) (Nat.sub_le _ _)
      _ = 4 * q ^ 14 := by ring
  have hP : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ 32 * q ^ 15 := by
    refine hR.trans ?_
    calc 2 ^ (120).factorization 2 * (_ * f) ≤ 8 * ((4 * q ^ 14) * f) :=
          Nat.mul_le_mul hc8 (Nat.mul_le_mul (h1.trans hX) le_rfl)
      _ ≤ 8 * ((4 * q ^ 14) * q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 32 * q ^ 15 := by ring
  have h2 := P_ge h81
  have h3 : 16 * q ^ 16 ≤ n ^ 4 := by
    have : (2 * q ^ 4) ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
    calc 16 * q ^ 16 = (2 * q ^ 4) ^ 4 := by ring
      _ ≤ n ^ 4 := this
  have hq0 : 0 < q := by omega
  have := cancel_pow (q := q) (m := 15) (e := 1) (N := 16) (K1 := 2085136) (K2 := 5120000) hq0
    (by norm_num) (by
      calc 2085136 * q ^ 16 = 130321 * (16 * q ^ 16) := by ring
        _ ≤ 130321 * n ^ 4 := Nat.mul_le_mul_left _ h3
        _ ≤ 160000 * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := h2
        _ ≤ 160000 * (32 * q ^ 15) := Nat.mul_le_mul_left _ hP
        _ = 5120000 * q ^ 15 := by ring)
  rw [pow_one] at this
  omega

end CFSG.Applications.LeanEval.FiveTransitive.ExcNumeric
