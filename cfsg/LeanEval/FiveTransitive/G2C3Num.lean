module

public import LeanEval.FiveTransitive.ExcNumeric

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.ExcNumeric

/-- **G2, `p = 3`.**  The weaker orbit bound `q³ ≤ 2n`. -/
theorem g2_numeric3 {f n : ℕ} (hf : 1 ≤ f) (h81 : 81 ≤ n)
    (hn : (3 ^ f) ^ 3 ≤ 2 * n)
    (hR : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ 3 ^ (120).factorization 3 *
      (((3 ^ f) ^ 6 * ((3 ^ f) ^ 6 - 1) * ((3 ^ f) ^ 2 - 1)) /
        3 ^ (((3 ^ f) ^ 6 * ((3 ^ f) ^ 6 - 1) * ((3 ^ f) ^ 2 - 1)).factorization 3) *
          (f * (if (3 : ℕ) = 3 then 2 else 1)))) : False := by
  have hp : Nat.Prime 3 := by norm_num
  have hp2 := hp.two_le
  have hc := (c_cases hp).2 (by norm_num)
  obtain ⟨q, hq⟩ : ∃ q, q = 3 ^ f := ⟨_, rfl⟩
  rw [← hq] at hR hn
  have hfq : f * 3 ≤ q := hq ▸ fp_le hp2 hf
  have hpq : 3 ≤ q := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ f := Nat.pow_le_pow_right (by omega) hf
      _ = q := hq.symm
  have hL : q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1) = 3 ^ (f * 6) * ((q ^ 6 - 1) * (q ^ 2 - 1)) := by
    rw [hq, pow_mul]; ring
  have h1 := ordCompl_le hp hL
  have hX : (q ^ 6 - 1) * (q ^ 2 - 1) ≤ q ^ 8 := by
    calc (q ^ 6 - 1) * (q ^ 2 - 1) ≤ q ^ 6 * q ^ 2 :=
          Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      _ = q ^ 8 := by ring
  have hi : (if (3 : ℕ) = 3 then 2 else 1) ≤ 2 := by simp
  have hP : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ 2 * q ^ 9 := by
    refine hR.trans ?_
    calc _ ≤ 3 * (q ^ 8 * (f * 2)) :=
          Nat.mul_le_mul hc (Nat.mul_le_mul (h1.trans hX) (Nat.mul_le_mul_left _ hi))
      _ = (f * 3) * (2 * q ^ 8) := by ring
      _ ≤ q * (2 * q ^ 8) := Nat.mul_le_mul_right _ hfq
      _ = 2 * q ^ 9 := by ring
  by_cases hq3 : q ≤ 3
  · have hq3' : q = 3 := by omega
    subst hq3'
    have : 80 * 79 * 78 * 77 ≤ (n - 1) * (n - 2) * (n - 3) * (n - 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
    norm_num at this hP
    omega
  · have h2 := P_ge h81
    have h3 : q ^ 12 ≤ 16 * n ^ 4 := by
      have : (q ^ 3) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left hn 4
      calc q ^ 12 = (q ^ 3) ^ 4 := by ring
        _ ≤ (2 * n) ^ 4 := this
        _ = 16 * n ^ 4 := by ring
    have hq0 : 0 < q := by omega
    have := cancel_pow (q := q) (m := 9) (e := 3) (N := 12) (K1 := 130321) (K2 := 5120000) hq0
      (by norm_num) (by
        calc 130321 * q ^ 12 ≤ 130321 * (16 * n ^ 4) := Nat.mul_le_mul_left _ h3
          _ = 16 * (130321 * n ^ 4) := by ring
          _ ≤ 16 * (160000 * ((n - 1) * (n - 2) * (n - 3) * (n - 4))) := Nat.mul_le_mul_left _ h2
          _ ≤ 16 * (160000 * (2 * q ^ 9)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP)
          _ = 5120000 * q ^ 9 := by ring)
    have h64 : 4 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega

end CFSG.Applications.LeanEval.FiveTransitive.ExcNumeric
