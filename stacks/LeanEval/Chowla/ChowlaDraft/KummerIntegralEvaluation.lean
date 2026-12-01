module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KummerAffineNormalization
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.Place

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Evaluation of integral functions on the Kummer cover

Integral functions on the cover over `k[X]` lie in the affine coordinate ring, giving evaluation at affine points, the integral coordinates `X`, `Y`, and the maximal ideal of each point.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial FunctionField
noncomputable section
variable {k ι : Type*} [Field k] [Fintype ι] (D : KummerCoverData k ι)

/-- Every polynomial-integral function has a preimage in the actual affine coordinate ring. -/
theorem kummerIntegers_mem_affine (z : ringOfIntegers k (KummerCover D)) :
    (z : KummerCover D) ∈ (kummerAffineToCover D).range := by
  apply kummerCover_integral_exists D
  have hz : IsIntegral k[X] (z : KummerCover D) := z.property
  apply IsIntegral.map_of_comp_eq (algebraMap k[X] (KummerAffineBase D))
    (RingHom.id (KummerCover D)) ?_ hz
  apply RingHom.ext
  intro f
  change algebraMap (RatFunc k) (KummerCover D)
      (algebraMap (KummerAffineBase D) (RatFunc k) (algebraMap k[X] (KummerAffineBase D) f)) =
    algebraMap k[X] (KummerCover D) f
  rw [←IsScalarTower.algebraMap_apply k[X] (KummerAffineBase D) (RatFunc k),
    ←IsScalarTower.algebraMap_apply k[X] (RatFunc k) (KummerCover D)]

/-- The actual polynomial ring of integers maps into the actual affine coordinate algebra. -/
def kummerIntegersToAffine : ringOfIntegers k (KummerCover D) →ₐ[k] KummerAffineCoordinate D :=
  (AlgEquiv.ofInjective (kummerAffineToCover D) (kummerAffineToCover_injective D)).symm.toAlgHom.comp
    ((IsScalarTower.toAlgHom k (ringOfIntegers k (KummerCover D)) (KummerCover D)).codRestrict
      (kummerAffineToCover D).range (kummerIntegers_mem_affine D))

/-- Coercion of the integral-to-affine map. -/
@[simp] theorem kummerIntegersToAffine_coe (z : ringOfIntegers k (KummerCover D)) :
    kummerAffineToCover D (kummerIntegersToAffine D z)=z := by
  change ((AlgEquiv.ofInjective (kummerAffineToCover D) (kummerAffineToCover_injective D))
    ((AlgEquiv.ofInjective (kummerAffineToCover D) (kummerAffineToCover_injective D)).symm
      ⟨z,kummerIntegers_mem_affine D z⟩) : KummerCover D)=z
  rw [AlgEquiv.apply_symm_apply]

/-- Genuine affine evaluation extends to every actual integral function. -/
def kummerIntegralEval (z : KummerAffinePoint D) : ringOfIntegers k (KummerCover D) →ₐ[k] k :=
  (kummerAffineEval D z).comp (kummerIntegersToAffine D)

/-- The x-coordinate is an actual integral function. -/
def kummerIntegralX : ringOfIntegers k (KummerCover D) := algebraMap k[X] _ X

/-- The integral map sends the integral `X` to the affine `x`. -/
@[simp] theorem kummerIntegersToAffine_X :
    kummerIntegersToAffine D (kummerIntegralX D)=kummerAffineX D := by
  apply kummerAffineToCover_injective D
  rw [kummerIntegersToAffine_coe,kummerAffineToCover_X]
  exact IsScalarTower.algebraMap_apply k[X] (RatFunc k) _ X

/-- Integral evaluation of `X` at a point is its first coordinate. -/
@[simp] theorem kummerIntegralEval_X (z : KummerAffinePoint D) :
    kummerIntegralEval D z (kummerIntegralX D)=z.val.1 := by
  simp [kummerIntegralEval]

/-- The actual Kummer root is integral over k[X], by its explicit monic equation. -/
theorem kummerCover_root_isIntegral : IsIntegral k[X] D.root := by
  refine ⟨X^D.m-C D.rhsPolynomial,monic_X_pow_sub_C _ D.m_pos.ne',?_⟩
  change aeval D.root (X^D.m-C D.rhsPolynomial)=0
  simp only [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero]
  simpa only [KummerCoverData.rhs,←IsScalarTower.algebraMap_apply k[X] (RatFunc k) (KummerCover D)]
    using D.root_equation

/-- The distinguished y-coordinate as an actual integral function. -/
def kummerIntegralY : ringOfIntegers k (KummerCover D) := ⟨D.root,kummerCover_root_isIntegral D⟩

/-- The integral map sends the integral root `Y` to the affine `y`. -/
@[simp] theorem kummerIntegersToAffine_Y :
    kummerIntegersToAffine D (kummerIntegralY D)=kummerAffineY D := by
  apply kummerAffineToCover_injective D
  rw [kummerIntegersToAffine_coe,kummerAffineToCover_Y]
  rfl

/-- Integral evaluation of `Y` at a point is its second coordinate. -/
@[simp] theorem kummerIntegralEval_Y (z : KummerAffinePoint D) :
    kummerIntegralEval D z (kummerIntegralY D)=z.val.2 := by
  simp [kummerIntegralEval]

/-- The integral evaluation is surjective since it fixes ground-field constants. -/
theorem kummerIntegralEval_surjective (z : KummerAffinePoint D) :
    Function.Surjective (kummerIntegralEval D z) := by
  intro r
  exact ⟨algebraMap k _ r,(kummerIntegralEval D z).commutes r⟩

/-- The actual evaluation ideal in the polynomial ring of integers. -/
def kummerIntegralPointIdeal (z : KummerAffinePoint D) : Ideal (ringOfIntegers k (KummerCover D)) :=
  RingHom.ker (kummerIntegralEval D z)

/-- The kernel of integral evaluation at an affine point is a maximal ideal. -/
theorem kummerIntegralPointIdeal_isMaximal (z : KummerAffinePoint D) :
    (kummerIntegralPointIdeal D z).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (kummerIntegralEval_surjective D z)

/-- The actual integral residue quotient is k as a k-algebra. -/
def kummerIntegralPointQuotient (z : KummerAffinePoint D) :
    (ringOfIntegers k (KummerCover D) ⧸ kummerIntegralPointIdeal D z) ≃ₐ[k] k :=
  Ideal.quotientKerAlgEquivOfSurjective (kummerIntegralEval_surjective D z)

/-- The two integral coordinates recover each point from its integral evaluation ideal. -/
theorem kummerIntegralPointIdeal_injective : Function.Injective (kummerIntegralPointIdeal D) := by
  intro z w h
  have he (v : ringOfIntegers k (KummerCover D)) : kummerIntegralEval D z v=kummerIntegralEval D w v := by
    have hm : v-algebraMap k _ (kummerIntegralEval D z v) ∈ kummerIntegralPointIdeal D z := by
      change kummerIntegralEval D z (v-algebraMap k _ (kummerIntegralEval D z v))=0
      simp
    rw [h] at hm
    change kummerIntegralEval D w (v-algebraMap k _ (kummerIntegralEval D z v))=0 at hm
    have hh : kummerIntegralEval D w v-kummerIntegralEval D z v=0 := by simpa using hm
    exact (sub_eq_zero.mp hh).symm
  apply Subtype.ext
  apply Prod.ext
  · simpa only [kummerIntegralEval_X] using he (kummerIntegralX D)
  · simpa only [kummerIntegralEval_Y] using he (kummerIntegralY D)

/-- The integral point ideal is nonzero, since it contains the nonzero function X-x. -/
theorem kummerIntegralPointIdeal_ne_bot (z : KummerAffinePoint D) :
    kummerIntegralPointIdeal D z ≠ ⊥ := by
  intro h
  have hm : kummerIntegralX D-algebraMap k _ z.val.1 ∈ kummerIntegralPointIdeal D z := by
    change kummerIntegralEval D z (_-_)=0
    simp
  rw [h,Ideal.mem_bot] at hm
  have hcoeff : (X : k[X])=C z.val.1 := by
    apply (algebraMap (RatFunc k) (KummerCover D)).injective.comp
      (IsFractionRing.injective k[X] (RatFunc k))
    change algebraMap (RatFunc k) (KummerCover D) (algebraMap k[X] (RatFunc k) X)=
      algebraMap (RatFunc k) (KummerCover D) (algebraMap k[X] (RatFunc k) (C z.val.1))
    rw [←IsScalarTower.algebraMap_apply k[X] (RatFunc k) (KummerCover D),
      ←IsScalarTower.algebraMap_apply k[X] (RatFunc k) (KummerCover D)]
    have hh := congrArg (fun r : ringOfIntegers k (KummerCover D) => (r : KummerCover D))
      (sub_eq_zero.mp hm)
    change algebraMap k[X] (KummerCover D) X=algebraMap k _ z.val.1 at hh
    rw [←Polynomial.algebraMap_eq,←IsScalarTower.algebraMap_apply k k[X] (KummerCover D)]
    exact hh
  exact Polynomial.X_ne_C z.val.1 hcoeff

end
end ChowlaAndTwinPrimeOverFqT
