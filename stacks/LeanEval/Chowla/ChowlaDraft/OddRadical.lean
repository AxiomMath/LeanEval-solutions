module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DivisorFactorization

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! The squarefree part retaining exactly the odd prime multiplicities. -/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F]

/-- The normalized prime factors occurring with odd multiplicity. -/
noncomputable def oddFactorSet (D : F[X]) : Finset F[X] :=
  (normalizedFactors D).toFinset.filter (fun P => Odd ((normalizedFactors D).count P))

/-- The monic odd-multiplicity radical; its value at zero is one. -/
noncomputable def oddRadical (D : F[X]) : F[X] := ∏ P ∈ oddFactorSet D, P

/-- The monic square root of the even-multiplicity part. -/
noncomputable def squarePart (D : F[X]) : F[X] :=
  ∏ P ∈ (normalizedFactors D).toFinset, P ^ ((normalizedFactors D).count P / 2)

@[simp]
theorem oddFactorSet_zero : oddFactorSet (0 : F[X]) = ∅ := by
  simp [oddFactorSet]

@[simp]
theorem oddRadical_zero : oddRadical (0 : F[X]) = 1 := by
  simp [oddRadical]

@[simp]
theorem squarePart_zero : squarePart (0 : F[X]) = 1 := by
  simp [squarePart]

/-- The odd factors form a submultiset of all normalized factors. -/
theorem oddFactorSet_val_le (D : F[X]) :
    (oddFactorSet D).val ≤ normalizedFactors D := by
  rw [Multiset.le_iff_subset (oddFactorSet D).nodup]
  intro P hP
  exact Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1

/-- The selected prime product is monic, including the empty product. -/
theorem monic_oddRadical (D : F[X]) : (oddRadical D).Monic := by
  by_cases hD : D = 0
  · simp [hD]
  apply Polynomial.monic_prod_of_monic (oddFactorSet D) id
  intro P hP
  exact ((Polynomial.mem_normalizedFactors_iff hD).mp
    (Multiset.subset_of_le (oddFactorSet_val_le D) hP)).2.1

/-- The square part is monic. -/
theorem monic_squarePart (D : F[X]) : (squarePart D).Monic := by
  by_cases hD : D = 0
  · simp [hD]
  apply Polynomial.monic_prod_of_monic
  intro P hP
  exact (((Polynomial.mem_normalizedFactors_iff hD).mp
    (Multiset.mem_toFinset.mp hP)).2.1).pow _

/-- The radical has exactly the selected normalized factors, without repetitions. -/
theorem normalizedFactors_oddRadical (D : F[X]) :
    normalizedFactors (oddRadical D) = (oddFactorSet D).val := by
  by_cases hD : D = 0
  · simp [hD]
  unfold oddRadical
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
  exact normalizedFactors_submultiset_prod hD (oddFactorSet_val_le D)

/-- The odd-multiplicity radical is squarefree. -/
theorem squarefree_oddRadical (D : F[X]) : Squarefree (oddRadical D) := by
  apply (squarefree_iff_nodup_normalizedFactors (monic_oddRadical D).ne_zero).mpr
  rw [normalizedFactors_oddRadical]
  exact (oddFactorSet D).nodup

/-- Every factor retained by the odd radical divides the original polynomial. -/
theorem oddRadical_dvd (D : F[X]) : oddRadical D ∣ D := by
  by_cases hD : D = 0
  · simp [hD]
  apply (dvd_iff_normalizedFactors_le_normalizedFactors (monic_oddRadical D).ne_zero hD).mpr
  rw [normalizedFactors_oddRadical]
  exact oddFactorSet_val_le D

/-- Membership in the radical's factor multiset is precisely odd multiplicity. -/
theorem mem_normalizedFactors_oddRadical_iff (D P : F[X]) :
    P ∈ normalizedFactors (oddRadical D) ↔ Odd ((normalizedFactors D).count P) := by
  rw [normalizedFactors_oddRadical]
  change P ∈ oddFactorSet D ↔ _
  rw [oddFactorSet, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ?_), h⟩
    have he := Nat.odd_iff.mp h
    omega

/-- Splitting every multiplicity into its parity and twice its half gives the factors. -/
theorem prod_normalizedFactors_eq_oddRadical_mul_squarePart_sq (D : F[X]) :
    (normalizedFactors D).prod = oddRadical D * squarePart D ^ 2 := by
  rw [Finset.prod_multiset_count]
  unfold oddRadical squarePart oddFactorSet
  rw [Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro P hP
  by_cases hodd : Odd ((normalizedFactors D).count P)
  · rw [ite_eq_left hodd, ← pow_mul]
    have he : (normalizedFactors D).count P = 1 + (normalizedFactors D).count P / 2 * 2 := by
      have := Nat.odd_iff.mp hodd
      omega
    conv_lhs => rw [he]
    rw [pow_add, pow_one]
  · rw [ite_eq_right hodd, one_mul, ← pow_mul]
    congr 1
    have := Nat.odd_iff.not.mp hodd
    omega

/-- The leading coefficient is the only scalar left after removing the monic factors. -/
theorem eq_C_leadingCoeff_mul_oddRadical_mul_squarePart_sq (D : F[X]) :
    D = Polynomial.C D.leadingCoeff * oddRadical D * squarePart D ^ 2 := by
  rw [mul_assoc, ← prod_normalizedFactors_eq_oddRadical_mul_squarePart_sq,
    Polynomial.leadingCoeff_mul_prod_normalizedFactors]

/-- Every nonzero polynomial is a nonzero scalar times its odd radical times a monic square. -/
theorem exists_eq_C_mul_oddRadical_mul_sq {D : F[X]} (hD : D ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ B : F[X], B.Monic ∧
      D = Polynomial.C c * oddRadical D * B ^ 2 := by
  exact ⟨D.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hD,
    squarePart D, monic_squarePart D, eq_C_leadingCoeff_mul_oddRadical_mul_squarePart_sq D⟩

/-- The odd radical cannot have larger degree than a nonzero input. -/
theorem natDegree_oddRadical_le {D : F[X]} (hD : D ≠ 0) :
    (oddRadical D).natDegree ≤ D.natDegree :=
  Polynomial.natDegree_le_of_dvd (oddRadical_dvd D) hD

end ChowlaAndTwinPrimeOverFqT
