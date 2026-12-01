module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Affine algebra of a Kummer equation

The quotient `R[Y]/(Y^m - u)` (`KummerAffineAlgebra`), its explicit basis, and its standard-étale presentation when `u` and `m` are units.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
noncomputable section
variable (R : Type*) [CommRing R] [Nontrivial R]

/-- The genuine Kummer affine quotient. -/
abbrev KummerAffineAlgebra (m : ℕ) (u : R) := AdjoinRoot (X^m-C u)

/-- The explicit rank-m basis of a monic Kummer quotient. -/
def kummerAffineBasis {m : ℕ} (hm : 0< m) (u : R) :
    Module.Basis (Fin m) R (KummerAffineAlgebra R m u) :=
  ((AdjoinRoot.isAdjoinRootMonic _ (monic_X_pow_sub_C u (Nat.ne_of_gt hm))).basis).reindex
    (finCongr (natDegree_X_pow_sub_C (n := m) (r := u)))

/-- The Kummer affine algebra is finite and free over the base of rank `m`. -/
theorem kummerAffineAlgebra_finite_free {m : ℕ} (hm : 0< m) (u : R) :
    Module.Finite R (KummerAffineAlgebra R m u) ∧
    Module.Free R (KummerAffineAlgebra R m u) ∧
    Module.finrank R (KummerAffineAlgebra R m u)=m := by
  refine ⟨Module.Finite.of_basis (kummerAffineBasis R hm u),
    Module.Free.of_basis (kummerAffineBasis R hm u),?_⟩
  simpa using Module.finrank_eq_card_basis (kummerAffineBasis R hm u)

omit [Nontrivial R]

/-- A concrete Bézout identity for Kummer polynomials on the unit locus. -/
theorem kummerAffine_bezout {m : ℕ} (hm : 0< m) (u v w : R)
    (hv : (m : R)*v=1) (hw : u*w=1) :
    derivative (X^m-C u) * (C (v*w)*X) + (X^m-C u)*(-C w) = (1 : R[X]) := by
  have hp : (X : R[X])^m = X^(m-1)*X := by rw [←pow_succ,Nat.sub_add_cancel hm]
  rw [derivative_sub,derivative_X_pow,derivative_C,sub_zero]
  calc
    _ = C ((m : R)*v)*C w*(X^(m-1)*X) - C w*X^m+C (u*w) := by
      simp only [map_mul]
      ring
    _ = 1 := by rw [←hp,hv,hw]; simp

/-- The unit Kummer equation has an actual standard-étale presentation. -/
def kummerAffineStandardEtalePair {m : ℕ} (hm : 0< m) (u : Rˣ) (hv : IsUnit (m : R)) :
    StandardEtalePair R where
  f := X^m-C (u : R)
  monic_f := monic_X_pow_sub_C _ (Nat.ne_of_gt hm)
  g := 1
  cond := ⟨C (((hv.unit⁻¹ : Rˣ) : R)*((u⁻¹ : Rˣ) : R))*X,
    -C ((u⁻¹ : Rˣ) : R),0,by
      simpa only [pow_zero] using kummerAffine_bezout R hm (u : R)
        ((hv.unit⁻¹ : Rˣ) : R) ((u⁻¹ : Rˣ) : R)
        (by simpa only [hv.unit_spec] using Units.mul_inv hv.unit) (Units.mul_inv u)⟩

/-- Its standard presentation identifies with the actual quotient. -/
def kummerAffineStandardEtaleEquiv {m : ℕ} (hm : 0< m) (u : Rˣ) (hv : IsUnit (m : R)) :
    (kummerAffineStandardEtalePair R hm u hv).Ring ≃ₐ[R] KummerAffineAlgebra R m (u : R) := by
  let P := kummerAffineStandardEtalePair R hm u hv
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by
    change IsUnit (AdjoinRoot.mk _ 1)
    simp
  exact P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnit (R := AdjoinRoot P.f)
      (S := Localization.Away (AdjoinRoot.mk P.f P.g))
      (AdjoinRoot.mk P.f P.g) hu).symm.restrictScalars R)

/-- The actual Kummer affine quotient is standard étale when m and the right-hand side are units. -/
theorem kummerAffineAlgebra_isStandardEtale {m : ℕ} (hm : 0< m) (u : Rˣ)
    (hv : IsUnit (m : R)) : Algebra.IsStandardEtale R (KummerAffineAlgebra R m (u : R)) :=
  Algebra.IsStandardEtale.of_equiv (kummerAffineStandardEtaleEquiv R hm u hv)

end
end ChowlaAndTwinPrimeOverFqT
