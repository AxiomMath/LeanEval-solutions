module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! The standard natural-valued von Mangoldt function on polynomials. -/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F]

/-- The polynomial von Mangoldt function: the degree of the unique normalized prime
factor for prime powers, and zero when the prime support does not have size one. -/
noncomputable def vonMangoldt (f : F[X]) : ℕ :=
  if (normalizedFactors f).toFinset.card = 1 then
    ∑ P ∈ (normalizedFactors f).toFinset, P.natDegree
  else 0

/-- The von Mangoldt function vanishes at zero. -/
@[simp]
theorem vonMangoldt_zero : vonMangoldt (0 : F[X]) = 0 := by
  simp [vonMangoldt, normalizedFactors_zero]

/-- The von Mangoldt function vanishes at one. -/
@[simp]
theorem vonMangoldt_one : vonMangoldt (1 : F[X]) = 0 := by
  simp [vonMangoldt, normalizedFactors_one]

/-- Units have no prime factors and hence have zero von Mangoldt value. -/
theorem vonMangoldt_eq_zero_of_isUnit {f : F[X]} (hf : IsUnit f) : vonMangoldt f = 0 := by
  have hfac := (normalizedFactors_eq_zero_iff hf.ne_zero).mpr hf
  simp [vonMangoldt, hfac]

/-- The value on a positive power of a monic irreducible is the degree of its base. -/
theorem vonMangoldt_prime_pow {P : F[X]} (hP : P.Monic) (hirr : Irreducible P)
    {m : ℕ} (hm : 1 ≤ m) : vonMangoldt (P ^ m) = P.natDegree := by
  have hm0 : m ≠ 0 := by omega
  simp [vonMangoldt, normalizedFactors_of_irreducible_pow hirr m,
    hP.normalize_eq_self, Multiset.toFinset_replicate, hm0]

/-- The von Mangoldt function is bounded by the polynomial degree. -/
theorem vonMangoldt_le_natDegree (f : F[X]) : vonMangoldt f ≤ f.natDegree := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hs : (normalizedFactors f).toFinset.card = 1
  · obtain ⟨P, hP⟩ := Finset.card_eq_one.mp hs
    have hmem : P ∈ normalizedFactors f := by
      apply Multiset.mem_toFinset.mp
      rw [hP]
      exact Finset.mem_singleton_self P
    have hd := Polynomial.natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hmem) hf
    unfold vonMangoldt
    rw [if_pos hs, hP, Finset.sum_singleton]
    exact hd
  · unfold vonMangoldt
    rw [if_neg hs]
    exact Nat.zero_le _

/-- A monic polynomial with nonzero von Mangoldt value is a positive prime power. -/
theorem exists_prime_pow_of_vonMangoldt_ne_zero {f : F[X]} (hf : f.Monic)
    (hΛ : vonMangoldt f ≠ 0) :
    ∃ (P : F[X]) (m : ℕ), P.Monic ∧ Irreducible P ∧ 1 ≤ m ∧ f = P ^ m := by
  have hs : (normalizedFactors f).toFinset.card = 1 := by
    by_contra h
    exact hΛ (by unfold vonMangoldt; rw [if_neg h])
  obtain ⟨P, hP⟩ := Finset.card_eq_one.mp hs
  have hmem : P ∈ normalizedFactors f := by
    apply Multiset.mem_toFinset.mp
    rw [hP]
    exact Finset.mem_singleton_self P
  have hprops := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp hmem
  have hrep : normalizedFactors f = Multiset.replicate (normalizedFactors f).card P := by
    apply Multiset.eq_replicate_of_mem
    intro Q hQ
    have hQ' : Q ∈ (normalizedFactors f).toFinset := Multiset.mem_toFinset.mpr hQ
    rw [hP] at hQ'
    exact Finset.mem_singleton.mp hQ'
  refine ⟨P, (normalizedFactors f).card, hprops.2.1, hprops.1, ?_, ?_⟩
  · apply Nat.succ_le_of_lt
    apply Multiset.card_pos.mpr
    intro hz
    simp [hz] at hmem
  · calc
      f = (normalizedFactors f).prod := by
        rw [prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]
      _ = P ^ (normalizedFactors f).card :=
        (congrArg Multiset.prod hrep).trans (Multiset.prod_replicate _ _)

/-- The nonzero support on monic polynomials is exactly the positive prime powers. -/
theorem vonMangoldt_ne_zero_iff {f : F[X]} (hf : f.Monic) :
    vonMangoldt f ≠ 0 ↔
      ∃ (P : F[X]) (m : ℕ), P.Monic ∧ Irreducible P ∧ 1 ≤ m ∧ f = P ^ m := by
  constructor
  · exact exists_prime_pow_of_vonMangoldt_ne_zero hf
  · rintro ⟨P, m, hP, hirr, hm, rfl⟩
    rw [vonMangoldt_prime_pow hP hirr hm]
    exact (not_congr hP.natDegree_eq_zero).mpr hirr.ne_one

end ChowlaAndTwinPrimeOverFqT
