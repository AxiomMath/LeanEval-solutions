module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum.Prime

/-!
# Th, classes 15a/15b: abstract power computations for `r = c * u` and `s = c * u⁻¹`

`c` of order 5 and `u` of order 3, commuting (in Th: `c = c5`, `u = u0 = el5 1`).  Then `r` and `s`
have order 15, `r ^ 6 = s ^ 6 = c`, `r ^ 10 = u`, `s ^ 10 = u⁻¹`.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

variable {G : Type*} [Group G] {c u : G}

theorem r15_facts (hcu : Commute c u) (hc5 : c ^ 5 = 1) (hu3 : u ^ 3 = 1) (hc : c ≠ 1)
    (hu : u ≠ 1) :
    orderOf (c * u) = 15 ∧ (c * u) ^ 6 = c ∧ (c * u) ^ 10 = u := by
  have hc6 : c ^ 6 = c := by rw [pow_succ, hc5, one_mul]
  have hu10 : u ^ 10 = u := by
    rw [show 10 = 3 * 3 + 1 by norm_num, pow_succ, pow_mul, hu3, one_pow, one_mul]
  have hu6 : u ^ 6 = 1 := by rw [show 6 = 3 * 2 by norm_num, pow_mul, hu3, one_pow]
  have hc10 : c ^ 10 = 1 := by rw [show 10 = 5 * 2 by norm_num, pow_mul, hc5, one_pow]
  refine ⟨?_, ?_, ?_⟩
  · have ho : orderOf c = 5 := by
      haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      exact orderOf_eq_prime hc5 hc
    have ho' : orderOf u = 3 := by
      haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      exact orderOf_eq_prime hu3 hu
    have := hcu.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ho, ho']; decide)
    rw [this, ho, ho']
  · rw [hcu.mul_pow, hc6, hu6, mul_one]
  · rw [hcu.mul_pow, hc10, hu10, one_mul]

theorem s15_facts (hcu : Commute c u) (hc5 : c ^ 5 = 1) (hu3 : u ^ 3 = 1) (hc : c ≠ 1)
    (hu : u ≠ 1) :
    orderOf (c * u⁻¹) = 15 ∧ (c * u⁻¹) ^ 6 = c ∧ (c * u⁻¹) ^ 10 = u⁻¹ := by
  have h3 : u⁻¹ ^ 3 = 1 := by rw [inv_pow, hu3, inv_one]
  exact r15_facts hcu.inv_right hc5 h3 hc (inv_ne_one.2 hu)

theorem inv_sq_of_cube (hu3 : u ^ 3 = 1) : (u⁻¹) ^ 2 = u := by
  rw [inv_pow]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ]; exact hu3)

theorem s15_eq_pow (hcu : Commute c u) (hc5 : c ^ 5 = 1) (hu3 : u ^ 3 = 1) :
    c * u⁻¹ = (c * u) ^ 11 := by
  have hc11 : c ^ 11 = c := by
    rw [show 11 = 5 * 2 + 1 by norm_num, pow_succ, pow_mul, hc5, one_pow, one_mul]
  have hu11 : u ^ 11 = u⁻¹ := by
    rw [show 11 = 3 * 3 + 2 by norm_num, pow_add, pow_mul, hu3, one_pow, one_mul]
    exact (inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hu3) : u⁻¹ = u ^ 2).symm
  rw [hcu.mul_pow, hc11, hu11]

theorem s30_eq_pow {i : G} (hcu : Commute c u) (hci : Commute c i) (hui : Commute u i)
    (hc5 : c ^ 5 = 1) (hu3 : u ^ 3 = 1) (hi2 : i ^ 2 = 1) :
    c * (u * i)⁻¹ = (c * (u * i)) ^ 11 := by
  have hc11 : c ^ 11 = c := by
    rw [show 11 = 5 * 2 + 1 by norm_num, pow_succ, pow_mul, hc5, one_pow, one_mul]
  have hu11 : u ^ 11 = u⁻¹ := by
    rw [show 11 = 3 * 3 + 2 by norm_num, pow_add, pow_mul, hu3, one_pow, one_mul]
    exact (inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hu3) : u⁻¹ = u ^ 2).symm
  have hi11 : i ^ 11 = i⁻¹ := by
    rw [show 11 = 2 * 5 + 1 by norm_num, pow_succ, pow_mul, hi2, one_pow, one_mul]
    exact (inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hi2)).symm
  have hi' : i⁻¹ = i := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hi2)
  rw [(hcu.mul_right hci).mul_pow, hui.mul_pow, hc11, hu11, hi11, hi', mul_inv_rev, hi']
  have : u⁻¹ * i = i * u⁻¹ := hui.symm.inv_right.eq.symm
  rw [this]

end CFSG.LeanEval.Ore.ThD
