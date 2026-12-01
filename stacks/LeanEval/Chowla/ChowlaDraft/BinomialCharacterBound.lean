module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Binomial factor in the short-character estimate

Exponential upper bound on binomial coefficients and the absorption of the binomial factor of the short-character estimate into a power saving, under the field-size hypothesis of Corollary 2.7.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

/-- The standard exponential upper bound for a binomial coefficient. -/
theorem choose_le_exp_mul_div_pow (m t : ℕ) (ht : 0 < t) :
    (m.choose t : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (t : ℝ)) ^ t := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hfactor := Real.pow_div_factorial_le_exp (t : ℝ) (Nat.cast_nonneg t) t
  have he : Real.exp (t : ℝ) = (Real.exp 1) ^ t := by
    simpa only [mul_one] using Real.exp_nat_mul 1 t
  rw [he] at hfactor
  calc
    (m.choose t : ℝ) ≤ (m : ℝ) ^ t / (t.factorial : ℝ) := Nat.choose_le_pow_div t m
    _ = ((m : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) ^ t / (t.factorial : ℝ)) := by
      rw [div_pow]
      field_simp
    _ ≤ ((m : ℝ) / (t : ℝ)) ^ t * (Real.exp 1) ^ t :=
      mul_le_mul_of_nonneg_left hfactor (pow_nonneg (div_nonneg (Nat.cast_nonneg m)
        (Nat.cast_nonneg t)) t)
    _ = (Real.exp 1 * (m : ℝ) / (t : ℝ)) ^ t := by
      rw [← mul_pow]
      congr 1
      ring

/-- The binomial factor in the short-character estimate is absorbed by a power saving. -/
theorem binomial_character_bound {q η β : ℝ} (hq : 1 < q) (hη : 0 < η)
    (m t : ℕ) (ht : 0 < t) (hmt : η * (m : ℝ) ≤ t)
    (hscale : Real.exp 1 / η ≤ q ^ ((1 : ℝ) / 2 - β)) :
    ((m - 1).choose t : ℝ) * q ^ ((t : ℝ) / 2) ≤
      q ^ ((1 - β) * (t : ℝ)) := by
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have he0 := (Real.exp_pos (1 : ℝ)).le
  have hr : Real.exp 1 * (m : ℝ) / (t : ℝ) ≤ Real.exp 1 / η := by
    apply (div_le_div_iff₀ htR hη).mpr
    have hm := mul_le_mul_of_nonneg_left hmt he0
    nlinarith
  have hc : ((m - 1).choose t : ℝ) ≤ (q ^ ((1 : ℝ) / 2 - β)) ^ t := by
    calc
      ((m - 1).choose t : ℝ) ≤ (m.choose t : ℝ) := by
        exact_mod_cast Nat.choose_le_choose t (Nat.sub_le m 1)
      _ ≤ (Real.exp 1 * (m : ℝ) / (t : ℝ)) ^ t := choose_le_exp_mul_div_pow m t ht
      _ ≤ (q ^ ((1 : ℝ) / 2 - β)) ^ t := pow_le_pow_left₀
        (div_nonneg (mul_nonneg he0 (Nat.cast_nonneg m)) htR.le) (hr.trans hscale) t
  calc
    ((m - 1).choose t : ℝ) * q ^ ((t : ℝ) / 2) ≤
        (q ^ ((1 : ℝ) / 2 - β)) ^ t * q ^ ((t : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (le_trans zero_le_one hq.le) _)
    _ = q ^ ((1 - β) * (t : ℝ)) := by
      rw [← Real.rpow_mul_natCast (le_trans zero_le_one hq.le),
        ← Real.rpow_add (lt_trans zero_lt_one hq)]
      congr 1
      ring

/-- The field-size hypothesis in Corollary 2.7 implies the required exponential gap. -/
theorem exp_div_le_rpow_of_field_bound {q η β : ℝ} (hη : 0 < η) (hβ : β < 1 / 2)
    (hq : (Real.exp 1 / η) ^ (2 / (1 - 2 * β)) ≤ q) :
    Real.exp 1 / η ≤ q ^ ((1 : ℝ) / 2 - β) := by
  have hbase : 0 ≤ Real.exp 1 / η := (div_pos (Real.exp_pos 1) hη).le
  have hden : 1 - 2 * β ≠ 0 := by linarith
  have hi : 2 / (1 - 2 * β) * ((1 : ℝ) / 2 - β) = 1 := by
    field_simp
  calc
    Real.exp 1 / η = (Real.exp 1 / η) ^ (2 / (1 - 2 * β) * ((1 : ℝ) / 2 - β)) := by
      rw [hi, Real.rpow_one]
    _ = ((Real.exp 1 / η) ^ (2 / (1 - 2 * β))) ^ ((1 : ℝ) / 2 - β) :=
      Real.rpow_mul hbase _ _
    _ ≤ q ^ ((1 : ℝ) / 2 - β) := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hq (by linarith)

end ChowlaAndTwinPrimeOverFqT
