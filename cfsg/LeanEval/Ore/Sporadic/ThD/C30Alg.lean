module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum.Prime

/-!
# Th, classes 30a/30b: the abstract power computations for `r = c * (u * i)` and `s = c * (u * i)⁻¹`

`c` of order 5, `u` of order 3, `i` an involution, pairwise commuting (in Th: `c = c5`, `u = u0 = el5 1`,
`i = el5 2996`, all in `L = C(c5)`).  Then `r` and `s` have order 30, `r ^ 6 = s ^ 6 = c`,
`r ^ 100 = u`, `s ^ 100 = u⁻¹`.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

variable {G : Type*} [Group G] {c u i : G}

theorem r30_pow (hcu : Commute c u) (hci : Commute c i) (hui : Commute u i) (n : ℕ) :
    (c * (u * i)) ^ n = c ^ n * (u ^ n * i ^ n) := by
  rw [(hcu.mul_right hci).mul_pow]
  rw [hui.mul_pow]

theorem s30_pow (hcu : Commute c u) (hci : Commute c i) (hui : Commute u i) (n : ℕ) :
    (c * (u * i)⁻¹) ^ n = c ^ n * ((u ^ n)⁻¹ * (i ^ n)⁻¹) := by
  have e : (u * i)⁻¹ = u⁻¹ * i⁻¹ := by rw [mul_inv_rev, (hui.symm.inv_inv).eq]
  rw [e]
  have h1 : Commute c u⁻¹ := hcu.inv_right
  have h2 : Commute c i⁻¹ := hci.inv_right
  have h3 : Commute u⁻¹ i⁻¹ := hui.inv_left.inv_right
  rw [(h1.mul_right h2).mul_pow, h3.mul_pow, inv_pow, inv_pow]

theorem r30_facts (hcu : Commute c u) (hci : Commute c i) (hui : Commute u i)
    (hc5 : c ^ 5 = 1) (hu3 : u ^ 3 = 1) (hi2 : i ^ 2 = 1) (hc : c ≠ 1) (hu : u ≠ 1) (hi : i ≠ 1) :
    orderOf (c * (u * i)) = 30 ∧ (c * (u * i)) ^ 6 = c ∧ (c * (u * i)) ^ 100 = u := by
  have hu4 : u ^ 4 = u := by rw [pow_succ, hu3, one_mul]
  have hc6 : c ^ 6 = c := by rw [pow_succ, hc5, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) ?_ ?_
    · rw [r30_pow hcu hci hui]
      have : c ^ 30 = 1 := by rw [show 30 = 5 * 6 by norm_num, pow_mul, hc5, one_pow]
      have h2 : u ^ 30 = 1 := by rw [show 30 = 3 * 10 by norm_num, pow_mul, hu3, one_pow]
      have h3 : i ^ 30 = 1 := by rw [show 30 = 2 * 15 by norm_num, pow_mul, hi2, one_pow]
      rw [this, h2, h3]; simp
    · intro p hp hpd
      have : p = 2 ∨ p = 3 ∨ p = 5 := by
        have h30 : p ∣ 2 * 3 * 5 := hpd
        rcases (Nat.Prime.dvd_mul hp).1 h30 with h | h
        · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
          · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
        · right; right; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h
      rcases this with rfl | rfl | rfl
      · -- r^15 = i
        rw [r30_pow hcu hci hui]
        have h1 : c ^ (30 / 2) = 1 := by rw [show 30 / 2 = 5 * 3 by norm_num, pow_mul, hc5, one_pow]
        have h2 : u ^ (30 / 2) = 1 := by rw [show 30 / 2 = 3 * 5 by norm_num, pow_mul, hu3, one_pow]
        have h3 : i ^ (30 / 2) = i := by
          rw [show 30 / 2 = 2 * 7 + 1 by norm_num, pow_succ, pow_mul, hi2, one_pow, one_mul]
        rw [h1, h2, h3]; simpa using hi
      · -- r^10 = u
        rw [r30_pow hcu hci hui]
        have h1 : c ^ (30 / 3) = 1 := by rw [show 30 / 3 = 5 * 2 by norm_num, pow_mul, hc5, one_pow]
        have h2 : u ^ (30 / 3) = u := by
          rw [show 30 / 3 = 3 * 3 + 1 by norm_num, pow_succ, pow_mul, hu3, one_pow, one_mul]
        have h3 : i ^ (30 / 3) = 1 := by rw [show 30 / 3 = 2 * 5 by norm_num, pow_mul, hi2, one_pow]
        rw [h1, h2, h3]; simpa using hu
      · -- r^6 = c
        rw [r30_pow hcu hci hui]
        have h1 : c ^ (30 / 5) = c := by rw [show 30 / 5 = 6 by norm_num, hc6]
        have h2 : u ^ (30 / 5) = 1 := by rw [show 30 / 5 = 3 * 2 by norm_num, pow_mul, hu3, one_pow]
        have h3 : i ^ (30 / 5) = 1 := by rw [show 30 / 5 = 2 * 3 by norm_num, pow_mul, hi2, one_pow]
        rw [h1, h2, h3]; simpa using hc
  · rw [r30_pow hcu hci hui]
    have h2 : u ^ 6 = 1 := by rw [show 6 = 3 * 2 by norm_num, pow_mul, hu3, one_pow]
    have h3 : i ^ 6 = 1 := by rw [show 6 = 2 * 3 by norm_num, pow_mul, hi2, one_pow]
    rw [hc6, h2, h3]; simp
  · rw [r30_pow hcu hci hui]
    have h1 : c ^ 100 = 1 := by rw [show 100 = 5 * 20 by norm_num, pow_mul, hc5, one_pow]
    have h2 : u ^ 100 = u := by
      rw [show 100 = 3 * 33 + 1 by norm_num, pow_succ, pow_mul, hu3, one_pow, one_mul]
    have h3 : i ^ 100 = 1 := by rw [show 100 = 2 * 50 by norm_num, pow_mul, hi2, one_pow]
    rw [h1, h2, h3]; simp

theorem s30_facts (hcu : Commute c u) (hci : Commute c i) (hui : Commute u i)
    (hc5 : c ^ 5 = 1) (hu3 : u ^ 3 = 1) (hi2 : i ^ 2 = 1) (hc : c ≠ 1) (hu : u ≠ 1) (hi : i ≠ 1) :
    orderOf (c * (u * i)⁻¹) = 30 ∧ (c * (u * i)⁻¹) ^ 6 = c ∧ (c * (u * i)⁻¹) ^ 100 = u⁻¹ := by
  have hi' : i⁻¹ = i := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hi2)
  have e : (u * i)⁻¹ = u⁻¹ * i := by
    rw [mul_inv_rev, hi']; exact hui.inv_left.eq.symm
  rw [e]
  have h3 : u⁻¹ ^ 3 = 1 := by rw [inv_pow, hu3, inv_one]
  exact r30_facts hcu.inv_right hci hui.inv_left hc5 h3 hi2 hc (inv_ne_one.2 hu) hi

end CFSG.LeanEval.Ore.ThD
