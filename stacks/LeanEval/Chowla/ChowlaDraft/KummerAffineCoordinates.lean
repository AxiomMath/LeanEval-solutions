module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KummerAffineAlgebra
public import LeanEval.Chowla.ChowlaDraft.KummerCover

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Coordinates on the Kummer affine line

The localization where the Kummer right-hand side is invertible, the affine coordinate algebra with coordinates `X`, `Y`, and evaluation at points off the branch locus.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
noncomputable section
variable {k ι : Type*} [Field k] [Fintype ι] (D : KummerCoverData k ι)

/-- The open line where the actual Kummer right-hand side is invertible. -/
abbrev KummerAffineBase := Localization.Away D.rhsPolynomial

/-- The canonical coefficient map to the rational function field. -/
def kummerAffineBaseToRatFunc : KummerAffineBase D →ₐ[k] RatFunc k :=
  IsLocalization.Away.liftAlgHom D.rhsPolynomial
    (f := IsScalarTower.toAlgHom k k[X] (RatFunc k))
    (isUnit_iff_ne_zero.mpr D.rhs_ne_zero)

/-- The localized base is nontrivial. -/
instance kummerAffineBaseNontrivial : Nontrivial (KummerAffineBase D) :=
  (kummerAffineBaseToRatFunc D).toRingHom.domain_nontrivial

/-- The localized x-coordinate. -/
def kummerAffineBaseX : KummerAffineBase D := algebraMap k[X] _ X

/-- The actual localized right-hand side. -/
def kummerAffineBaseRHS : KummerAffineBase D := algebraMap k[X] _ D.rhsPolynomial

/-- Evaluation on the precise nonvanishing locus of the right-hand side. -/
def kummerAffineBaseEval (x : k) (hx : D.rhsPolynomial.eval x ≠ 0) :
    KummerAffineBase D →ₐ[k] k :=
  IsLocalization.Away.liftAlgHom D.rhsPolynomial (f := Polynomial.aeval x)
    (by simpa using isUnit_iff_ne_zero.mpr hx)

/-- Evaluation of the localized `x` at a point off the branch locus. -/
@[simp] theorem kummerAffineBaseEval_X (x : k) (hx : D.rhsPolynomial.eval x ≠ 0) :
    kummerAffineBaseEval D x hx (kummerAffineBaseX D) = x := by
  simp [kummerAffineBaseEval, kummerAffineBaseX, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]

/-- Evaluation of the localized right-hand side at a point off the branch locus. -/
@[simp] theorem kummerAffineBaseEval_RHS (x : k) (hx : D.rhsPolynomial.eval x ≠ 0) :
    kummerAffineBaseEval D x hx (kummerAffineBaseRHS D) = D.rhsPolynomial.eval x := by
  simp [kummerAffineBaseEval, kummerAffineBaseRHS, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]

/-- The actual coordinate algebra of the tame Kummer cover on its unit locus. -/
abbrev KummerAffineCoordinate := KummerAffineAlgebra (KummerAffineBase D) D.m (kummerAffineBaseRHS D)

/-- The two actual affine coordinates in the quotient. -/
def kummerAffineX : KummerAffineCoordinate D := algebraMap (KummerAffineBase D) _ (kummerAffineBaseX D)
/-- The distinguished `y`-coordinate, the root of `Y^m - rhs`. -/
def kummerAffineY : KummerAffineCoordinate D := AdjoinRoot.root _

/-- An actual point of the unramified affine Kummer curve. Exponent-zero factors cause no exclusion. -/
abbrev KummerAffinePoint := {xy : k × k // D.rhsPolynomial.eval xy.1 ≠ 0 ∧ xy.2^D.m = D.rhsPolynomial.eval xy.1}

/-- Every actual point gives the genuine coordinate evaluation. -/
def kummerAffineEval (z : KummerAffinePoint D) : KummerAffineCoordinate D →ₐ[k] k :=
  AdjoinRoot.liftAlgHom _ (kummerAffineBaseEval D z.val.1 z.property.1) z.val.2 (by
    simpa [sub_eq_zero] using z.property.2)

/-- Evaluation of `x` at an affine point is its first coordinate. -/
@[simp] theorem kummerAffineEval_X (z : KummerAffinePoint D) :
    kummerAffineEval D z (kummerAffineX D) = z.val.1 := by
  change AdjoinRoot.liftAlgHom _ _ _ _ (AdjoinRoot.of _ (kummerAffineBaseX D)) = _
  rw [AdjoinRoot.liftAlgHom_of, kummerAffineBaseEval_X]

/-- Evaluation of `y` at an affine point is its second coordinate. -/
@[simp] theorem kummerAffineEval_Y (z : KummerAffinePoint D) :
    kummerAffineEval D z (kummerAffineY D) = z.val.2 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Every evaluation onto the ground field is surjective. -/
theorem kummerAffineEval_surjective (z : KummerAffinePoint D) :
    Function.Surjective (kummerAffineEval D z) := by
  intro c
  exact ⟨algebraMap k _ c, by simp⟩

/-- The actual rational evaluation ideal. -/
def kummerAffinePointIdeal (z : KummerAffinePoint D) : Ideal (KummerAffineCoordinate D) :=
  RingHom.ker (kummerAffineEval D z)

/-- Each evaluation ideal is maximal. -/
theorem kummerAffinePointIdeal_isMaximal (z : KummerAffinePoint D) :
    (kummerAffinePointIdeal D z).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (kummerAffineEval_surjective D z)

/-- The residue quotient is canonically the ground field as a k-algebra. -/
def kummerAffinePointQuotient (z : KummerAffinePoint D) :
    (KummerAffineCoordinate D ⧸ kummerAffinePointIdeal D z) ≃ₐ[k] k :=
  Ideal.quotientKerAlgEquivOfSurjective (kummerAffineEval_surjective D z)

/-- Distinct affine points determine distinct maximal evaluation ideals. -/
theorem kummerAffinePointIdeal_injective : Function.Injective (kummerAffinePointIdeal D) := by
  intro z w h
  have he (v : KummerAffineCoordinate D) : kummerAffineEval D z v = kummerAffineEval D w v := by
    have hm : v-algebraMap k _ (kummerAffineEval D z v) ∈ kummerAffinePointIdeal D z := by
      change kummerAffineEval D z (v-algebraMap k _ (kummerAffineEval D z v)) = 0
      simp
    rw [h] at hm
    change kummerAffineEval D w (v-algebraMap k _ (kummerAffineEval D z v)) = 0 at hm
    have hh : kummerAffineEval D w v-kummerAffineEval D z v = 0 := by simpa using hm
    exact (sub_eq_zero.mp hh).symm
  apply Subtype.ext
  apply Prod.ext
  · simpa only [kummerAffineEval_X] using he (kummerAffineX D)
  · simpa only [kummerAffineEval_Y] using he (kummerAffineY D)

/-- The actual coordinate algebra is finite free of rank m and standard étale. -/
theorem kummerAffineCoordinate_finite_etale :
    Module.Finite (KummerAffineBase D) (KummerAffineCoordinate D) ∧
    Module.Free (KummerAffineBase D) (KummerAffineCoordinate D) ∧
    Module.finrank (KummerAffineBase D) (KummerAffineCoordinate D) = D.m ∧
    Algebra.IsStandardEtale (KummerAffineBase D) (KummerAffineCoordinate D) := by
  let R := KummerAffineBase D
  let u : Rˣ := Units.mkOfMulEqOne (kummerAffineBaseRHS D)
    (IsLocalization.Away.invSelf D.rhsPolynomial)
    (IsLocalization.Away.mul_invSelf (S := R) D.rhsPolynomial)
  have hm : IsUnit (D.m : R) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr D.tame).map (algebraMap k R)
  have hf := kummerAffineAlgebra_finite_free R D.m_pos (kummerAffineBaseRHS D)
  exact ⟨hf.1, hf.2.1, hf.2.2, kummerAffineAlgebra_isStandardEtale R D.m_pos u hm⟩

end
end ChowlaAndTwinPrimeOverFqT
