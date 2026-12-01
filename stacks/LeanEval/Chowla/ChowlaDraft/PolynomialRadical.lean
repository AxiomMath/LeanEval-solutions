module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.OddRadical
public import LeanEval.Chowla.ChowlaDraft.SquareRootClasses

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Full prime support and the squarefree parity decomposition of polynomials. -/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F]

/-- The monic product of the distinct normalized prime factors. Its value at zero is one. -/
noncomputable def polynomialRadical (D : F[X]) : F[X] :=
  ∏ P ∈ (normalizedFactors D).toFinset, P

@[simp]
theorem polynomialRadical_zero : polynomialRadical (0 : F[X]) = 1 := by
  simp [polynomialRadical]

/-- The distinct normalized factors form a submultiset of the factors with multiplicity. -/
theorem normalizedFactorSet_val_le (D : F[X]) :
    (normalizedFactors D).toFinset.val ≤ normalizedFactors D := by
  rw [Multiset.le_iff_subset (normalizedFactors D).toFinset.nodup]
  exact fun _ h => Multiset.mem_toFinset.mp h

/-- The radical is monic, including the empty product. -/
theorem monic_polynomialRadical (D : F[X]) : (polynomialRadical D).Monic := by
  by_cases hD : D = 0
  · simp [hD]
  apply Polynomial.monic_prod_of_monic
  intro P hP
  exact ((Polynomial.mem_normalizedFactors_iff hD).mp
    (Multiset.mem_toFinset.mp hP)).2.1

/-- The radical's factor multiset contains each normalized prime exactly once. -/
theorem normalizedFactors_polynomialRadical (D : F[X]) :
    normalizedFactors (polynomialRadical D) = (normalizedFactors D).toFinset.val := by
  by_cases hD : D = 0
  · simp [hD]
  unfold polynomialRadical
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
  exact normalizedFactors_submultiset_prod hD (normalizedFactorSet_val_le D)

/-- The full radical is squarefree. -/
theorem squarefree_polynomialRadical (D : F[X]) : Squarefree (polynomialRadical D) := by
  apply (squarefree_iff_nodup_normalizedFactors (monic_polynomialRadical D).ne_zero).mpr
  rw [normalizedFactors_polynomialRadical]
  exact (normalizedFactors D).toFinset.nodup

/-- The full radical divides the input polynomial. -/
theorem polynomialRadical_dvd (D : F[X]) : polynomialRadical D ∣ D := by
  by_cases hD : D = 0
  · simp [hD]
  apply (dvd_iff_normalizedFactors_le_normalizedFactors
    (monic_polynomialRadical D).ne_zero hD).mpr
  rw [normalizedFactors_polynomialRadical]
  exact normalizedFactorSet_val_le D

/-- Removing multiplicities does not change the prime divisors of a nonzero polynomial. -/
theorem irreducible_dvd_polynomialRadical_iff {D P : F[X]} (hD : D ≠ 0)
    (hP : Irreducible P) : P ∣ polynomialRadical D ↔ P ∣ D := by
  constructor
  · exact fun h => h.trans (polynomialRadical_dvd D)
  · intro h
    obtain ⟨Q, hQ, hPQ⟩ := exists_mem_normalizedFactors_of_dvd hD hP h
    apply hPQ.dvd.trans
    apply dvd_of_mem_normalizedFactors
    rw [normalizedFactors_polynomialRadical]
    exact Multiset.mem_toFinset.mpr hQ

/-- Prime divisors of the full radical are precisely prime divisors of the input. -/
theorem prime_dvd_polynomialRadical_iff {D P : F[X]} (hD : D ≠ 0)
    (hP : Prime P) : P ∣ polynomialRadical D ↔ P ∣ D :=
  irreducible_dvd_polynomialRadical_iff hD hP.irreducible

/-- The odd-multiplicity support is contained in the full prime support. -/
theorem oddRadical_dvd_polynomialRadical (D : F[X]) :
    oddRadical D ∣ polynomialRadical D := by
  apply (dvd_iff_normalizedFactors_le_normalizedFactors
    (monic_oddRadical D).ne_zero (monic_polynomialRadical D).ne_zero).mpr
  rw [normalizedFactors_oddRadical, normalizedFactors_polynomialRadical,
    Multiset.le_iff_subset (oddFactorSet D).nodup]
  exact fun _ h => (Finset.mem_filter.mp h).1

/-- The full radical cannot have larger degree than a nonzero input. -/
theorem natDegree_polynomialRadical_le {D : F[X]} (hD : D ≠ 0) :
    (polynomialRadical D).natDegree ≤ D.natDegree :=
  Polynomial.natDegree_le_of_dvd (polynomialRadical_dvd D) hD

/-- Removing a gcd preserves squarefreeness. -/
theorem squarefree_div_gcd {R M : F[X]} (hs : Squarefree R) :
    Squarefree (R / gcd R M) :=
  Squarefree.squarefree_of_dvd (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left R M)) hs

/-- A squarefree polynomial and any polynomial share all their common prime factors in
 their gcd: the complementary divisor is coprime to the second input. -/
theorem isCoprime_div_gcd_of_squarefree {R M : F[X]} (hR : R ≠ 0)
    (hs : Squarefree R) : IsCoprime (R / gcd R M) M := by
  have hprod : gcd R M * (R / gcd R M) = R :=
    EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_left hR) (gcd_dvd_left R M)
  have hcop : IsRelPrime (gcd R M) (R / gcd R M) :=
    IsRelPrime.of_squarefree_mul (hprod.symm ▸ hs)
  apply IsRelPrime.isCoprime
  intro d hdQ hdM
  exact hcop (dvd_gcd (hdQ.trans (EuclideanDomain.div_dvd_of_dvd
    (gcd_dvd_left R M))) hdM) hdQ

/-- The part of the full radical outside a modulus is coprime to that modulus. -/
theorem isCoprime_polynomialRadical_div_gcd (D M : F[X]) :
    IsCoprime (polynomialRadical D / gcd (polynomialRadical D) M) M :=
  isCoprime_div_gcd_of_squarefree (monic_polynomialRadical D).ne_zero
    (squarefree_polynomialRadical D)

/-- Split a monic squarefree divisor of a product into monic coprime factors, the first
 dividing `M` and the second dividing `U` and coprime to `M`. No coprimality of `M,U` is needed. -/
theorem exists_monic_split_of_squarefree_dvd_mul {R M U : F[X]}
    (hR : R.Monic) (hs : Squarefree R) (h : R ∣ M * U) :
    ∃ AM AU : F[X], AM.Monic ∧ AU.Monic ∧ AM ∣ M ∧ AU ∣ U ∧
      IsCoprime AU M ∧ R = AM * AU := by
  refine ⟨gcd R M, R / gcd R M, monic_gcd_of_left_ne_zero hR.ne_zero,
    monic_div_gcd hR, gcd_dvd_right R M, div_gcd_dvd_of_dvd_mul hR.ne_zero h,
    isCoprime_div_gcd_of_squarefree hR.ne_zero hs, ?_⟩
  exact (EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_left hR.ne_zero)
    (gcd_dvd_left R M)).symm

/-- If the odd prime support is supported on `M*U`, the original polynomial is a nonzero
 scalar times a divisor of `M`, a divisor of `U` coprime to `M`, and a monic square. -/
theorem exists_eq_C_mul_divisors_mul_sq_of_oddRadical_dvd {D M U : F[X]}
    (hD : D ≠ 0) (h : oddRadical D ∣ M * U) :
    ∃ AM AU : F[X], AM.Monic ∧ AU.Monic ∧ AM ∣ M ∧ AU ∣ U ∧ IsCoprime AU M ∧
      ∃ c : F, c ≠ 0 ∧ ∃ B : F[X], B.Monic ∧
        D = Polynomial.C c * AM * AU * B ^ 2 := by
  obtain ⟨AM, AU, hAM, hAU, hdM, hdU, hcop, hsplit⟩ :=
    exists_monic_split_of_squarefree_dvd_mul (monic_oddRadical D)
      (squarefree_oddRadical D) h
  obtain ⟨c, hc, B, hB, hDB⟩ := exists_eq_C_mul_oddRadical_mul_sq hD
  refine ⟨AM, AU, hAM, hAU, hdM, hdU, hcop, c, hc, B, hB, ?_⟩
  rw [hDB, hsplit, mul_assoc (Polynomial.C c) AM AU]

end ChowlaAndTwinPrimeOverFqT
