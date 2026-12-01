module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.Pellet
public import LeanEval.Chowla.ChowlaDraft.PolynomialJacobi

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Derivative numerators, resultant reciprocity, and the derivative form of Pellet's formula. -/

namespace ChowlaAndTwinPrimeOverFqT

open _root_.Polynomial UniqueFactorizationMonoid
open scoped Classical

variable {F : Type*} [Field F]

/-- The derivative numerator of an affine polynomial depends on its variable part only
through the derivative of that part. -/
theorem affine_derivative_numerator (a g M : F[X]) :
    M * (a + g*M).derivative - M.derivative * (a + g*M) =
      M^2 * g.derivative + a.derivative*M - a*M.derivative := by
  rw [Polynomial.derivative_add, Polynomial.derivative_mul]
  ring

/-- A multiple of the monic polynomial may be removed from its derivative numerator
inside the resultant. -/
theorem resultant_derivative_numerator {A : F[X]} (hA : A.Monic) (M : F[X]) :
    A.resultant (M*A.derivative - M.derivative*A) =
      A.resultant M * A.resultant A.derivative := by
  have he : M*A.derivative - M.derivative*A = M*A.derivative + A*(-M.derivative) := by ring
  rw [he, monic_resultant_add_mul hA, monic_resultant_mul_right hA]

/-- The exact affine form of the derivative-resultant identity. -/
theorem resultant_affine_derivative_numerator (a g M : F[X]) (hA : (a+g*M).Monic) :
    (a+g*M).resultant (M^2*g.derivative+a.derivative*M-a*M.derivative) =
      (a+g*M).resultant M * (a+g*M).resultant (a+g*M).derivative := by
  rw [← affine_derivative_numerator]
  exact resultant_derivative_numerator hA M

variable [Fintype F]

/-- Reciprocity for the raw resultant-defined Jacobi symbols. In particular this
is polynomial Jacobi reciprocity for monic inputs; the displayed identity itself
requires no monicity assumptions. -/
theorem jacobiSymbol_reciprocity (A D : F[X]) :
    jacobiSymbol A D = quadraticChar F (-1) ^ (A.natDegree*D.natDegree) * jacobiSymbol D A := by
  unfold jacobiSymbol
  rw [Polynomial.resultant_comm A D A.natDegree D.natDegree, map_mul, map_pow]

/-- Normalizing a nonzero denominator introduces its leading-coefficient character
raised to the numerator degree. -/
theorem jacobiSymbol_normalize_denominator {D : F[X]} (hD : D ≠ 0) (A : F[X]) :
    jacobiSymbol D A = quadraticChar F D.leadingCoeff ^ A.natDegree *
      jacobiSymbol (normalize D) A := by
  have hnorm : Polynomial.C D.leadingCoeff * normalize D = D := by
    rw [← prod_normalizedFactors_eq hD, Polynomial.leadingCoeff_mul_prod_normalizedFactors]
  have hres := Polynomial.resultant_C_mul_left (normalize D) A
    (normalize D).natDegree A.natDegree D.leadingCoeff
  rw [hnorm, Polynomial.natDegree_normalize] at hres
  unfold jacobiSymbol
  rw [hres, map_mul, map_pow]
  simp only [Polynomial.natDegree_normalize]

/-- Reciprocity followed by monic normalization, suitable even when a derivative
numerator is not monic. -/
theorem jacobiSymbol_reciprocity_normalize (A : F[X]) {D : F[X]} (hD : D ≠ 0) :
    jacobiSymbol A D = quadraticChar F (-1) ^ (A.natDegree*D.natDegree) *
      quadraticChar F D.leadingCoeff ^ A.natDegree * jacobiSymbol (normalize D) A := by
  rw [jacobiSymbol_reciprocity, jacobiSymbol_normalize_denominator hD, mul_assoc]

/-- The modulus factor in an affine family depends only on the residue and the
explicit degree-parity sign. -/
theorem jacobiSymbol_affine_modulus (a g : F[X]) {M : F[X]} (hM : M.Monic) :
    jacobiSymbol (a+g*M) M = quadraticChar F (-1) ^ ((a+g*M).natDegree*M.natDegree) *
      jacobiSymbol M a := by
  rw [jacobiSymbol_reciprocity, jacobiSymbol_add_mul hM]

/-- The quadratic character of the derivative resultant differs from that of the
discriminant by the exact Sylvester sign. This includes the unit polynomial. -/
theorem jacobiSymbol_derivative {A : F[X]} (hA : A.Monic) :
    jacobiSymbol A A.derivative =
      quadraticChar F (-1) ^ (A.natDegree*(A.natDegree-1)/2) * quadraticChar F A.discr := by
  unfold jacobiSymbol
  rw [← monic_resultant_of_le hA (Polynomial.natDegree_derivative_le A),
    hA.resultant_deriv, map_mul, map_pow]

/-- Pellet's formula written using the derivative resultant, with both signs explicit. -/
theorem pellet_via_derivative_resultant (hF : ringChar F ≠ 2) {A : F[X]} (hA : A.Monic) :
    moebius A = (-1 : ℤ)^A.natDegree *
      quadraticChar F (-1) ^ (A.natDegree*(A.natDegree-1)/2) * jacobiSymbol A A.derivative := by
  have hχ : quadraticChar F (-1) ^ 2 = 1 := quadraticChar_sq_one (by simp)
  have hs : (quadraticChar F (-1) ^ (A.natDegree*(A.natDegree-1)/2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm _ 2, pow_mul, hχ, one_pow]
  rw [pellet_formula hF hA, jacobiSymbol_derivative hA]
  calc
    (-1 : ℤ)^A.natDegree * quadraticChar F A.discr =
        (-1 : ℤ)^A.natDegree *
          (quadraticChar F (-1) ^ (A.natDegree*(A.natDegree-1)/2)) ^ 2 *
          quadraticChar F A.discr := by rw [hs, mul_one]
    _ = _ := by ring

/-- The derivative-dependent Pellet identity retains the possible zero factor
coming from the modulus resultant; no coprimality is assumed. -/
theorem pellet_mul_jacobi_derivative_numerator (hF : ringChar F ≠ 2)
    {A : F[X]} (hA : A.Monic) (M : F[X]) :
    moebius A * jacobiSymbol A M = (-1 : ℤ)^A.natDegree *
      quadraticChar F (-1) ^ (A.natDegree*(A.natDegree-1)/2) *
      jacobiSymbol A (M*A.derivative-M.derivative*A) := by
  have hres : jacobiSymbol A (M*A.derivative-M.derivative*A) =
      jacobiSymbol A M * jacobiSymbol A A.derivative := by
    simp only [jacobiSymbol, resultant_derivative_numerator hA, map_mul]
  rw [pellet_via_derivative_resultant hF hA, hres]
  ring

/-- When the modulus and affine polynomial are coprime, the extra Jacobi sign can
be inverted by multiplying it once more. -/
theorem pellet_eq_jacobi_derivative_numerator (hF : ringChar F ≠ 2)
    {A M : F[X]} (hA : A.Monic) (hcop : IsCoprime A M) :
    moebius A = (-1 : ℤ)^A.natDegree *
      quadraticChar F (-1) ^ (A.natDegree*(A.natDegree-1)/2) * jacobiSymbol A M *
      jacobiSymbol A (M*A.derivative-M.derivative*A) := by
  have hs := jacobiSymbol_sq_eq_one hcop
  have he := pellet_mul_jacobi_derivative_numerator hF hA M
  calc
    moebius A = moebius A * (jacobiSymbol A M)^2 := by rw [hs, mul_one]
    _ = (moebius A * jacobiSymbol A M) * jacobiSymbol A M := by ring
    _ = _ := by rw [he]; ring

/-- In an affine family the final resultant numerator is controlled by `g.derivative`. -/
theorem pellet_affine_derivative_numerator (hF : ringChar F ≠ 2) (a g M : F[X])
    (hA : (a+g*M).Monic) :
    moebius (a+g*M) * jacobiSymbol (a+g*M) M = (-1 : ℤ)^(a+g*M).natDegree *
      quadraticChar F (-1) ^ ((a+g*M).natDegree*((a+g*M).natDegree-1)/2) *
      jacobiSymbol (a+g*M) (M^2*g.derivative+a.derivative*M-a*M.derivative) := by
  rw [← affine_derivative_numerator]
  exact pellet_mul_jacobi_derivative_numerator hF hA M

end ChowlaAndTwinPrimeOverFqT
