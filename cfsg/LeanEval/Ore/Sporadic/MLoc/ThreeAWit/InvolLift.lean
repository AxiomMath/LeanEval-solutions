module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Lifting a commuting involution through a central extension by `C₃`

If `K ≤ M`, `θ : K → J` has kernel `⟨z⟩` with `z` of order 3 central in `K`, and `u ∈ J` is an involution
commuting with `θ g`, then `g` commutes with an involution of `M`.
-/

public section

namespace CFSG.LeanEval.Ore.M

/-- **Involution lifting.** -/
theorem exists_invol_comm_of_cover {M J : Type*} [Group M] [Group J] (K : Subgroup M)
    (θ : K →* J) (hsurj : Function.Surjective θ) (z : M) (hz : orderOf z = 3)
    (hzc : ∀ x : K, (x : M) * z = z * x)
    (hker : ∀ x : K, θ x = 1 ↔ (x : M) ∈ Subgroup.zpowers z)
    (g : K) (u : J) (hu2 : u * u = 1) (hu1 : u ≠ 1) (hcomm : u * θ g = θ g * u) :
    ∃ w : M, orderOf w = 2 ∧ w * (g : M) = (g : M) * w := by
  obtain ⟨ut, hut⟩ := hsurj u
  have hz3 : z ^ 3 = 1 := by rw [← hz]; exact pow_orderOf_eq_one _
  -- `w0 = ut ^ 3`
  set w0 : K := ut ^ 3 with hw0
  have hθw0 : θ w0 = u := by
    rw [hw0, map_pow, hut]
    calc u ^ 3 = (u * u) * u := by rw [pow_succ, pow_two]
      _ = u := by rw [hu2, one_mul]
  have hsq : (((ut ^ 2 : K)) : M) ∈ Subgroup.zpowers z := by
    rw [← hker, map_pow, hut, pow_two, hu2]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hsq
  have hw2 : ((w0 : K) : M) ^ 2 = 1 := by
    have : (w0 ^ 2 : K) = (ut ^ 2) ^ 3 := by rw [hw0]; group
    have h2 : ((w0 : K) : M) ^ 2 = (z ^ k) ^ 3 := by
      rw [← Subgroup.coe_pow, this, Subgroup.coe_pow, hk]
    rw [h2, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz3, one_zpow]
  have hw1 : ((w0 : K) : M) ≠ 1 := by
    intro h
    have : w0 = 1 := Subtype.ext h
    rw [this, map_one] at hθw0
    exact hu1 hθw0.symm
  have hord : orderOf ((w0 : K) : M) = 2 := orderOf_eq_prime hw2 hw1
  refine ⟨(w0 : M), hord, ?_⟩
  -- commutator lies in the kernel
  have hcc : θ (w0 * g * w0⁻¹ * g⁻¹) = 1 := by
    simp only [map_mul, map_inv, hθw0]
    have e : u * θ g * u⁻¹ = θ g := by rw [hcomm]; group
    rw [e]; simp
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 ((hker _).1 hcc)
  set w : M := (w0 : M) with hwdef
  have hwinv : w⁻¹ = w := by
    rw [inv_eq_iff_mul_eq_one, ← pow_two, hw2]
  have hj' : w * (g : M) * w⁻¹ = z ^ j * (g : M) := by
    have h1 : z ^ j = w * (g : M) * w⁻¹ * (g : M)⁻¹ := by
      rw [hj]; simp [hwdef]
    rw [h1]; group
  have hwz : Commute w z := hzc w0
  have hzj : w * z ^ j * w⁻¹ = z ^ j := by
    rw [(hwz.zpow_right j).eq]; group
  have hdouble : (g : M) = z ^ (j + j) * (g : M) := by
    have hww : w * w = 1 := by rw [← pow_two, hw2]
    calc (g : M) = w * (w * (g : M) * w⁻¹) * w⁻¹ := by
          rw [hwinv]
          calc (g : M) = (w * w) * (g : M) * (w * w) := by rw [hww]; simp
            _ = _ := by simp only [mul_assoc]
      _ = w * (z ^ j * (g : M)) * w⁻¹ := by rw [hj']
      _ = (w * z ^ j * w⁻¹) * (w * (g : M) * w⁻¹) := by group
      _ = z ^ (j + j) * (g : M) := by rw [hzj, hj', zpow_add]; group
  have hz1 : z ^ (j + j) = 1 := by
    have := hdouble
    nth_rewrite 1 [← one_mul (g : M)] at this
    exact (mul_right_cancel this).symm
  have h3 : (3 : ℤ) ∣ j + j := by
    have := (orderOf_dvd_iff_zpow_eq_one (x := z) (i := j + j)).2 hz1
    rwa [hz] at this
  have h3j : (3 : ℤ) ∣ j := by omega
  have hzj1 : z ^ j = 1 :=
    (orderOf_dvd_iff_zpow_eq_one (x := z) (i := j)).1 (by rw [hz]; exact_mod_cast h3j)
  rw [hzj1, one_mul] at hj'
  calc w * (g : M) = w * (g : M) * w⁻¹ * w := by group
    _ = (g : M) * w := by rw [hj']

/-- Involution lifting from a class representative with even centraliser order. -/
theorem exists_invol_comm_of_cover_of_even {M J : Type*} [Group M] [Group J] [Finite J] (K : Subgroup M)
    (θ : K →* J) (hsurj : Function.Surjective θ) (z : M) (hz : orderOf z = 3)
    (hzc : ∀ x : K, (x : M) * z = z * x)
    (hker : ∀ x : K, θ x = 1 ↔ (x : M) ∈ Subgroup.zpowers z)
    (g : K) (r : J) (hconj : IsConj r (θ g)) (heven : 2 ∣ Nat.card (Subgroup.centralizer {r})) :
    ∃ w : M, orderOf w = 2 ∧ w * (g : M) = (g : M) * w := by
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 2 heven
  obtain ⟨c, hcx⟩ := isConj_iff.1 hconj
  have hu2 : (u : J) * u = 1 := by
    have : u ^ 2 = 1 := hu ▸ pow_orderOf_eq_one u
    have := congrArg Subtype.val this
    simpa [pow_two] using this
  have hu1 : (u : J) ≠ 1 := by
    intro h1
    have : u = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hu; omega
  have hur : r * u = u * r := (Subgroup.mem_centralizer_singleton_iff.1 u.2).symm
  refine exists_invol_comm_of_cover K θ hsurj z hz hzc hker g (c * u * c⁻¹) ?_ ?_ ?_
  · rw [show c * (u : J) * c⁻¹ * (c * u * c⁻¹) = c * (u * u) * c⁻¹ by group, hu2]; simp
  · intro h1
    apply hu1
    have : (u : J) = c⁻¹ * (c * u * c⁻¹) * c := by group
    rw [this, h1]; simp
  · rw [← hcx]
    calc c * (u : J) * c⁻¹ * (c * r * c⁻¹) = c * (u * r) * c⁻¹ := by group
      _ = c * (r * u) * c⁻¹ := by rw [hur]
      _ = _ := by group

end CFSG.LeanEval.Ore.M
