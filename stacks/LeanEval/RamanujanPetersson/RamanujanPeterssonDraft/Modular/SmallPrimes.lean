module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Defs
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.TauProduct

set_option maxSynthPendingDepth 3

/-!
# `τ(2)` and `τ(3)`

From `Δ = q ∏ (1 - qⁿ)²⁴` (`ModularForm.discriminant_eq_q_prod`): `τ(2) = -24`, `τ(3) = 252`.
-/

@[expose] public section

namespace RamanujanPetersson

open Polynomial

set_option maxRecDepth 10000 in
lemma one_sub_X_pow_pow_eq (m : ℕ) : (1 - X ^ m : ℤ[X]) ^ 24 =
    ∑ k ∈ Finset.range 25, C ((-1) ^ k * (Nat.choose 24 k : ℤ)) * X ^ (m * k) := by
  have : (1 - X ^ m : ℤ[X]) = -X ^ m + 1 := by ring
  rw [this, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_pow, one_pow, mul_one, pow_mul]
  simp only [map_mul, map_pow, map_neg, map_one, eq_intCast, Int.cast_natCast]
  ring

lemma coeff_one_sub_X_pow_pow (m j : ℕ) : ((1 - X ^ m : ℤ[X]) ^ 24).coeff j =
    ∑ k ∈ Finset.range 25, if j = m * k then (-1) ^ k * (Nat.choose 24 k : ℤ) else 0 := by
  rw [one_sub_X_pow_pow_eq, finset_sum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

lemma c1 : ((1 - X ^ 1 : ℤ[X]) ^ 24).coeff 0 = 1 ∧ ((1 - X ^ 1 : ℤ[X]) ^ 24).coeff 1 = -24 ∧
    ((1 - X ^ 1 : ℤ[X]) ^ 24).coeff 2 = 276 := by
  simp only [coeff_one_sub_X_pow_pow, Finset.sum_range_succ]
  norm_num [Nat.choose]

lemma c2 : ((1 - X ^ 2 : ℤ[X]) ^ 24).coeff 0 = 1 ∧ ((1 - X ^ 2 : ℤ[X]) ^ 24).coeff 1 = 0 ∧
    ((1 - X ^ 2 : ℤ[X]) ^ 24).coeff 2 = -24 := by
  simp only [coeff_one_sub_X_pow_pow, Finset.sum_range_succ]
  norm_num [Nat.choose]

lemma prod_two : (∏ i ∈ Finset.range 2, (1 - X ^ (i + 1)) ^ 24 : ℤ[X]) =
    (1 - X ^ 1) ^ 24 * (1 - X ^ 2) ^ 24 := by
  simp [Finset.prod_range_succ]

lemma prod_two_coeff : (∏ i ∈ Finset.range 2, (1 - X ^ (i + 1)) ^ 24 : ℤ[X]).coeff 1 = -24 ∧
    (∏ i ∈ Finset.range 2, (1 - X ^ (i + 1)) ^ 24 : ℤ[X]).coeff 2 = 252 := by
  obtain ⟨a0, a1, a2⟩ := c1
  obtain ⟨b0, b1, b2⟩ := c2
  simp only [pow_one] at a0 a1 a2
  rw [prod_two, coeff_mul, coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, a0, a1, a2, b0, b1, b2]

/-- **Node S1.** -/
theorem tau_two : tau 2 = -24 := by
  rw [tau_eq_coeff_prod 2 2 (by norm_num), coeff_X_mul]
  have := prod_two_coeff.1
  rw [this]; norm_num

/-- **Node S2.** -/
theorem tau_three : tau 3 = 252 := by
  rw [tau_eq_coeff_prod 3 2 (by norm_num), coeff_X_mul]
  have := prod_two_coeff.2
  rw [this]; norm_num

end RamanujanPetersson
