module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! The actual Artin–Schreier affine algebra is finite free and standard étale. -/
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
noncomputable section
variable (R : Type*) [CommRing R] [Nontrivial R]

/-- The affine Artin–Schreier defining polynomial over a coefficient ring. -/
def affineASPolynomial (p : ℕ) (f : R) : R[X] := X^p-X-C f

/-- The actual monogenic affine algebra. -/
abbrev AffineASAlgebra (p : ℕ) (f : R) := AdjoinRoot (affineASPolynomial R p f)

/-- The Artin–Schreier polynomial `X^p - X - f` is monic. -/
theorem affineASPolynomial_monic {p : ℕ} (hp : 1< p) (f : R) :
    (affineASPolynomial R p f).Monic := by
  rw [affineASPolynomial,sub_right_comm]
  apply (monic_X_pow_sub_C f (by omega : p≠0)).sub_of_left
  rw [degree_X,degree_X_pow_sub_C (by omega : 0< p)]
  exact_mod_cast hp

/-- The Artin–Schreier polynomial has degree `p`. -/
theorem affineASPolynomial_natDegree {p : ℕ} (hp : 1< p) (f : R) :
    (affineASPolynomial R p f).natDegree=p := by
  rw [affineASPolynomial,sub_right_comm,natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow_sub_C
  · simpa only [natDegree_X,natDegree_X_pow_sub_C] using hp

/-- The actual power basis of the coordinate algebra. -/
def affineASBasis {p : ℕ} (hp : 1< p) (f : R) :
    Module.Basis (Fin p) R (AffineASAlgebra R p f) :=
  ((AdjoinRoot.isAdjoinRootMonic _ (affineASPolynomial_monic R hp f)).basis).reindex
    (finCongr (affineASPolynomial_natDegree R hp f))

/-- The affine Artin–Schreier algebra is free of rank `p` over the base. -/
theorem affineASAlgebra_finrank {p : ℕ} (hp : 1< p) (f : R) :
    Module.finrank R (AffineASAlgebra R p f)=p := by
  simpa using Module.finrank_eq_card_basis (affineASBasis R hp f)

/-- The actual coordinate algebra is a finite free module. -/
theorem affineASAlgebra_finite_free {p : ℕ} (hp : 1< p) (f : R) :
    Module.Finite R (AffineASAlgebra R p f) ∧ Module.Free R (AffineASAlgebra R p f) :=
  ⟨Module.Finite.of_basis (affineASBasis R hp f),Module.Free.of_basis (affineASBasis R hp f)⟩

omit [Nontrivial R] in
/-- In characteristic p the derivative is the unit−1. -/
theorem affineASPolynomial_derivative (p : ℕ) [CharP R p] (f : R) :
    (affineASPolynomial R p f).derivative = -1 := by
  simp [affineASPolynomial,derivative_X_pow]

/-- A genuine standard-étale presentation; no denominator in the y-coordinate is required. -/
def affineASStandardEtalePair {p : ℕ} (hp : 1< p) [CharP R p] (f : R) :
    StandardEtalePair R where
  f := affineASPolynomial R p f
  monic_f := affineASPolynomial_monic R hp f
  g := 1
  cond := ⟨-1,0,0,by simp [affineASPolynomial_derivative R p f]⟩

/-- The standard-étale presentation is the actual root quotient. -/
def affineASStandardEtaleEquiv {p : ℕ} (hp : 1< p) [CharP R p] (f : R) :
    (affineASStandardEtalePair R hp f).Ring ≃ₐ[R] AffineASAlgebra R p f := by
  let P := affineASStandardEtalePair R hp f
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by
    change IsUnit (AdjoinRoot.mk _ 1)
    simp
  exact P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnit (R := AdjoinRoot P.f) (S := Localization.Away (AdjoinRoot.mk P.f P.g))
      (AdjoinRoot.mk P.f P.g) hu).symm.restrictScalars R)

/-- Standard étaleness holds for the actual affine quotient algebra. -/
theorem affineASAlgebra_isStandardEtale {p : ℕ} (hp : 1< p) [CharP R p] (f : R) :
    Algebra.IsStandardEtale R (AffineASAlgebra R p f) :=
  Algebra.IsStandardEtale.of_equiv (affineASStandardEtaleEquiv R hp f)

end
end ChowlaAndTwinPrimeOverFqT
