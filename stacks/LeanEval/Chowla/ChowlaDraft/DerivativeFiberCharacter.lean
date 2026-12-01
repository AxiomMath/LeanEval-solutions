module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DerivativeResultant
public import LeanEval.Chowla.ChowlaDraft.RadicalJacobi

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Möbius as sign times radical Jacobi on derivative fibers

On a fixed derivative fiber and degree stratum, the Möbius function equals a fixed sign (`derivativeFiberSign`) times the radical Jacobi character, or vanishes when the derivative numerator does.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open _root_.Polynomial UniqueFactorizationMonoid
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The scalar in the derivative-fiber character formula, depending only on the fixed data. -/
noncomputable def derivativeFiberSign (a M D : F[X]) (n : ℕ) : ℤ :=
  (-1 : ℤ)^n * quadraticChar F (-1) ^ (n*(n-1)/2) *
    (quadraticChar F (-1) ^ (n*M.natDegree) * jacobiSymbol M a) *
    (quadraticChar F (-1) ^ (n*D.natDegree) * quadraticChar F D.leadingCoeff ^ n)

/-- A nonzero derivative numerator and a coprime affine residue make the fixed scalar a sign. -/
theorem derivativeFiberSign_eq_one_or_neg_one (a M : F[X]) {D : F[X]} (hD : D ≠ 0)
    (hcop : IsCoprime M a) (n : ℕ) :
    derivativeFiberSign a M D n = 1 ∨ derivativeFiberSign a M D n = -1 := by
  have hp (z : ℤ) (hz : z^2=1) (k : ℕ) : (z^k)^2=1 := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul, hz, one_pow]
  have hm : (-1 : ℤ)^2=1 := by norm_num
  have hχ : quadraticChar F (-1)^2=1 := quadraticChar_sq_one (by simp)
  have hl : quadraticChar F D.leadingCoeff^2=1 :=
    quadraticChar_sq_one (Polynomial.leadingCoeff_ne_zero.mpr hD)
  have hs : derivativeFiberSign a M D n ^ 2 = 1 := by
    simp only [derivativeFiberSign, mul_pow, hp _ hm, hp _ hχ, hp _ hl,
      jacobiSymbol_sq_eq_one hcop, mul_one]
  exact sq_eq_one_iff.mp hs

/-- The exact raw derivative-fiber formula, with its scalar displayed. -/
theorem moebius_eq_derivativeFiberSign (hF : ringChar F ≠ 2)
    (a M : F[X]) (hM : M.Monic) (hcop : IsCoprime M a)
    {D : F[X]} (hD : D ≠ 0) {n : ℕ} (g : F[X])
    (hA : (a+g*M).Monic) (hdegree : (a+g*M).natDegree=n)
    (hderiv : M^2*g.derivative+a.derivative*M-a*M.derivative = D) :
    moebius (a+g*M) = derivativeFiberSign a M D n *
      radicalJacobi (Polynomial.monic_normalize hD)
        (Ideal.Quotient.mk (Ideal.span {polynomialRadical (normalize D)}) (a+g*M)) := by
  have hcopA : IsCoprime (a+g*M) M := (hcop.add_mul_right_right g).symm
  have he := pellet_eq_jacobi_derivative_numerator hF hA hcopA
  rw [affine_derivative_numerator, hderiv, jacobiSymbol_affine_modulus a g hM,
    jacobiSymbol_reciprocity_normalize _ hD, hdegree] at he
  rw [radicalJacobi_mk]
  simpa only [derivativeFiberSign, mul_assoc] using he

/-- On a fixed derivative fiber and degree stratum, Möbius is a fixed sign times a
quadratic character evaluated at the affine polynomial. -/
theorem exists_sign_mul_radicalJacobi_on_derivative_fiber (hF : ringChar F ≠ 2)
    (a M v : F[X]) (hM : M.Monic) (hcop : IsCoprime M a) (n : ℕ)
    (hD : M^2*v+a.derivative*M-a*M.derivative ≠ 0) :
    ∃ S : ℤ, (S=1 ∨ S = -1) ∧ ∀ g : F[X],
      (a+g*M).Monic → (a+g*M).natDegree=n → g.derivative=v →
      moebius (a+g*M) = S *
        radicalJacobi (Polynomial.monic_normalize hD)
          (Ideal.Quotient.mk
            (Ideal.span {polynomialRadical (normalize (M^2*v+a.derivative*M-a*M.derivative))})
            (a+g*M)) := by
  refine ⟨derivativeFiberSign a M _ n, derivativeFiberSign_eq_one_or_neg_one a M hD hcop n, ?_⟩
  intro g hA hdegree hg
  exact moebius_eq_derivativeFiberSign hF a M hM hcop hD g hA hdegree (by rw [hg])

/-- If the derivative numerator vanishes, every positive-degree monic member of the
coprime affine family has zero Möbius value. -/
theorem moebius_eq_zero_of_affine_derivative_numerator_eq_zero (hF : ringChar F ≠ 2)
    (a g M : F[X]) (hcop : IsCoprime M a) (hA : (a+g*M).Monic)
    (hdegree : 0 < (a+g*M).natDegree)
    (hD : M^2*g.derivative+a.derivative*M-a*M.derivative = 0) :
    moebius (a+g*M) = 0 := by
  have hcopA : IsCoprime (a+g*M) M := (hcop.add_mul_right_right g).symm
  have he := pellet_eq_jacobi_derivative_numerator hF hA hcopA
  rw [affine_derivative_numerator, hD] at he
  have hz : jacobiSymbol (a+g*M) 0 = 0 := by
    simp [jacobiSymbol, hdegree.ne']
  simpa only [hz, mul_zero] using he

end ChowlaAndTwinPrimeOverFqT
