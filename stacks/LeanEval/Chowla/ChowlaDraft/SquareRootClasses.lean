module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.MonicDivisors

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Divisor classes for square roots modulo a polynomial, in every characteristic. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable {F : Type*} [Field F]

/-- Use the canonical polynomial normalization when selecting gcds and lcms. -/
noncomputable scoped instance (priority := high) polynomialNormalizedGCDMonoid : NormalizedGCDMonoid F[X] := by
  classical
  exact @instNormalizedGCDMonoidOfStrongNormalizedGCDMonoid F[X] _ Polynomial.instStrongNormalizedGCDMonoid

/-- The `GCDMonoid` structure of the chosen normalized gcd monoid, with high priority so that it
wins over Mathlib's `Polynomial.instStrongNormalizedGCDMonoid`. -/
noncomputable scoped instance (priority := high) polynomialGCDMonoid : GCDMonoid F[X] :=
  polynomialNormalizedGCDMonoid.toGCDMonoid

open scoped ChowlaAndTwinPrimeOverFqT

/-- Removing the common factor of a modulus and a multiplier cancels that multiplier. -/
theorem div_gcd_dvd_of_dvd_mul {M A Z : F[X]} (hM : M ≠ 0)
    (h : M ∣ A * Z) : M / gcd M A ∣ Z := by
  have hG : gcd M A ≠ 0 := gcd_ne_zero_of_left hM
  have hcop := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hG
  apply hcop.dvd_of_dvd_mul_left
  obtain ⟨W, hW⟩ := h
  refine ⟨W, ?_⟩
  apply mul_left_cancel₀ hG
  calc
    gcd M A * (A / gcd M A * Z) = A * Z := by
      rw [← mul_assoc, EuclideanDomain.mul_div_cancel' hG (gcd_dvd_right M A)]
    _ = M * W := hW
    _ = gcd M A * (M / gcd M A * W) := by
      rw [← mul_assoc, EuclideanDomain.mul_div_cancel' hG (gcd_dvd_left M A)]

/-- The normalized polynomial gcd is monic as soon as its first argument is nonzero. -/
theorem monic_gcd_of_left_ne_zero {M A : F[X]} (hM : M ≠ 0) :
    (gcd M A).Monic := by
  classical
  have h := Polynomial.monic_normalize (gcd_ne_zero_of_left hM : gcd M A ≠ 0)
  have h2 : normalize (gcd M A) = gcd M A := normalize_gcd M A
  rwa [h2] at h

/-- A cofactor of a monic polynomial by its gcd remains monic. -/
theorem monic_div_gcd {M A : F[X]} (hM : M.Monic) :
    (M / gcd M A).Monic := by
  exact (monic_gcd_of_left_ne_zero hM.ne_zero).of_mul_monic_left (by
    rwa [EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_left hM.ne_zero)
      (gcd_dvd_left M A)])

/-- Cancelling a gcd loses at most the degree of its second input. -/
theorem natDegree_sub_le_natDegree_div_gcd {M A : F[X]}
    (hM : M ≠ 0) (hA : A ≠ 0) :
    M.natDegree - A.natDegree ≤ (M / gcd M A).natDegree := by
  have hG : gcd M A ≠ 0 := gcd_ne_zero_of_left hM
  have hsum : (gcd M A).natDegree + (M / gcd M A).natDegree = M.natDegree := by
    rw [← Polynomial.natDegree_mul hG (left_div_gcd_ne_zero hM),
      EuclideanDomain.mul_div_cancel' hG (gcd_dvd_left M A)]
  have hle := Polynomial.natDegree_le_of_dvd (gcd_dvd_right M A) hA
  omega

/-- The divisor label attached to a square-root congruence solution. -/
noncomputable def squareRootClass {N : F[X]} (hN : N.Monic) (B B₀ : F[X]) :
    monicDivisors N :=
  ⟨gcd N (B-B₀), monic_gcd_of_left_ne_zero hN.ne_zero, gcd_dvd_left N (B-B₀)⟩

/-- The polynomial underlying the divisor label of a square-root congruence solution is `gcd N (B - B₀)`. -/
@[simp]
theorem squareRootClass_coe {N : F[X]} (hN : N.Monic) (B B₀ : F[X]) :
    (squareRootClass hN B B₀ : F[X]) = gcd N (B-B₀) := rfl

/-- The complementary divisor controls the other factor of the difference of squares. -/
theorem squareRootClass_complement_dvd {N B B₀ : F[X]} (hN : N.Monic)
    (hB : N ∣ (B-B₀)*(B+B₀)) :
    N / (squareRootClass hN B B₀ : F[X]) ∣ B+B₀ :=
  div_gcd_dvd_of_dvd_mul hN.ne_zero hB

/-- Every divisor-class modulus is nonzero. -/
theorem squareRootClass_modulus_ne_zero {N : F[X]} (hN : N.Monic)
    (D : monicDivisors N) :
    lcm (D : F[X]) (N / (D : F[X])) ≠ 0 := by
  rw [ne_eq, lcm_eq_zero_iff]
  exact not_or_intro D.prop.1.ne_zero (monicDivisorComplement hN D).prop.1.ne_zero

/-- A divisor and its complement have an lcm of at least half the modulus degree. -/
theorem natDegree_le_two_mul_squareRootClass_modulus {N : F[X]} (hN : N.Monic)
    (D : monicDivisors N) :
    N.natDegree ≤ 2 * (lcm (D : F[X]) (N / (D : F[X]))).natDegree := by
  have hQ := squareRootClass_modulus_ne_zero hN D
  have hleft := Polynomial.natDegree_le_of_dvd (dvd_lcm_left (D : F[X]) (N / D)) hQ
  have hright := Polynomial.natDegree_le_of_dvd (dvd_lcm_right (D : F[X]) (N / D)) hQ
  have hsum := natDegree_add_monicDivisorComplement hN D
  change (D : F[X]).natDegree + (N / (D : F[X])).natDegree = N.natDegree at hsum
  omega

/-- Two roots carrying the same divisor label lie in one lcm residue class. -/
theorem squareRootClass_modulus_dvd_sub {N B C B₀ : F[X]} (hN : N.Monic)
    (hB : N ∣ (B-B₀)*(B+B₀)) (hC : N ∣ (C-B₀)*(C+B₀))
    (he : squareRootClass hN B B₀ = squareRootClass hN C B₀) :
    lcm (squareRootClass hN B B₀ : F[X])
      (N / (squareRootClass hN B B₀ : F[X])) ∣ B-C := by
  apply lcm_dvd
  · have h₁ : (squareRootClass hN B B₀ : F[X]) ∣ B-B₀ := gcd_dvd_right _ _
    have h₂ : (squareRootClass hN B B₀ : F[X]) ∣ C-B₀ := by
      rw [he]
      exact gcd_dvd_right _ _
    convert dvd_sub h₁ h₂ using 1
    abel
  · have h₁ := squareRootClass_complement_dvd hN hB
    have h₂ : N / (squareRootClass hN B B₀ : F[X]) ∣ C+B₀ := by
      rw [he]
      exact squareRootClass_complement_dvd hN hC
    convert dvd_sub h₁ h₂ using 1
    abel

end ChowlaAndTwinPrimeOverFqT
