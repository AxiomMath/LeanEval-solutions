module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KloostermanAffineNormalization
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.Place

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Evaluation of integral functions on the Kloosterman cover

The ring of integers of the cover over `k[X]` maps into the affine algebra, giving evaluation at unit affine points and maximal ideals of integral functions; evaluation is surjective.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial FunctionField
noncomputable section
variable (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
variable (a b c : k) [NeZero a]

/-- Every actual polynomial-integral function belongs to the embedded unit affine ring. -/
theorem kloostermanIntegers_mem_affine (z : ringOfIntegers k (KloostermanCover p a b c)) :
    (z : KloostermanCover p a b c) ∈ (kloostermanAffineToCover k p a b c).range := by
  apply kloostermanCover_integral_exists k (Fact.out : p.Prime).one_lt
  have hz : IsIntegral k[X] (z : KloostermanCover p a b c) := z.property
  apply IsIntegral.map_of_comp_eq (algebraMap k[X] (UnitAffineBase k))
    (RingHom.id (KloostermanCover p a b c)) ?_ hz
  apply RingHom.ext
  intro f
  change algebraMap (RatFunc k) (KloostermanCover p a b c)
      (algebraMap (UnitAffineBase k) (RatFunc k) (algebraMap k[X] (UnitAffineBase k) f)) =
    algebraMap k[X] (KloostermanCover p a b c) f
  rw [←IsScalarTower.algebraMap_apply k[X] (UnitAffineBase k) (RatFunc k),
    ←IsScalarTower.algebraMap_apply k[X] (RatFunc k) (KloostermanCover p a b c)]

/-- The actual polynomial ring of integers maps into the actual affine coordinate ring. -/
def kloostermanIntegersToAffine :
    ringOfIntegers k (KloostermanCover p a b c) →ₐ[k] KloostermanAffineAlgebra k p a b c :=
  (AlgEquiv.ofInjective (kloostermanAffineToCover k p a b c)
    (kloostermanAffineToCover_injective k (Fact.out : p.Prime).one_lt a b c)).symm.toAlgHom.comp
      ((IsScalarTower.toAlgHom k (ringOfIntegers k (KloostermanCover p a b c))
        (KloostermanCover p a b c)).codRestrict (kloostermanAffineToCover k p a b c).range
          (kloostermanIntegers_mem_affine k p a b c))

/-- Coercion of the integral-to-affine map. -/
@[simp] theorem kloostermanIntegersToAffine_coe
    (z : ringOfIntegers k (KloostermanCover p a b c)) :
    kloostermanAffineToCover k p a b c (kloostermanIntegersToAffine k p a b c z)=z := by
  change ((AlgEquiv.ofInjective (kloostermanAffineToCover k p a b c)
    (kloostermanAffineToCover_injective k (Fact.out : p.Prime).one_lt a b c))
      ((AlgEquiv.ofInjective (kloostermanAffineToCover k p a b c)
        (kloostermanAffineToCover_injective k (Fact.out : p.Prime).one_lt a b c)).symm
        ⟨z,kloostermanIntegers_mem_affine k p a b c z⟩) : KloostermanCover p a b c)=z
  rw [AlgEquiv.apply_symm_apply]

/-- Evaluation of actual integral functions at an actual unit affine solution. -/
def kloostermanIntegralEval (z : KloostermanAffinePoint k p a b c) :
    ringOfIntegers k (KloostermanCover p a b c) →ₐ[k] k :=
  (kloostermanAffineEval k p a b c z.val.1 z.val.2 z.property.1 z.property.2).comp (kloostermanIntegersToAffine k p a b c)

/-- The base coordinate as an actual polynomial-integral function. -/
def kloostermanIntegralX : ringOfIntegers k (KloostermanCover p a b c) :=
  algebraMap k[X] _ X

/-- The integral map sends the integral `X` to the affine coordinate `x`. -/
@[simp] theorem kloostermanIntegersToAffine_X :
    kloostermanIntegersToAffine k p a b c (kloostermanIntegralX k p a b c)=
      kloostermanAffineX k p a b c := by
  apply kloostermanAffineToCover_injective k (Fact.out : p.Prime).one_lt a b c
  rw [kloostermanIntegersToAffine_coe,kloostermanAffineToCover_X]
  exact IsScalarTower.algebraMap_apply k[X] (RatFunc k) _ X

/-- Integral evaluation of `X` at a point is its `x`-coordinate. -/
@[simp] theorem kloostermanIntegralEval_X (z : KloostermanAffinePoint k p a b c) :
    kloostermanIntegralEval k p a b c z (kloostermanIntegralX k p a b c)=z.val.1 := by
  simp [kloostermanIntegralEval]

/-- A monic equation with linear remainder gives integrality. -/
theorem isIntegral_of_pow_eq_linear {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (hn : 1< n) (r s : R) (y : S)
    (hy : y^n=algebraMap R S r*y+algebraMap R S s) : IsIntegral R y := by
  refine ⟨X^n-(C r*X+C s),monic_X_pow_sub ?_,?_⟩
  · apply lt_of_le_of_lt (degree_add_le_of_degree_le (degree_C_mul_X_le r)
      (degree_C_le.trans (by norm_num : (0 : WithBot ℕ) ≤ 1)))
    exact_mod_cast hn
  · change aeval y (X^n-(C r*X+C s))=0
    simpa only [map_sub,map_pow,map_add,map_mul,aeval_X,aeval_C,sub_eq_zero] using hy

/-- Multiplying the root by X clears the sole finite pole in the defining equation. -/
theorem kloostermanCover_integral_X_mul_root :
    IsIntegral k[X] (algebraMap (RatFunc k) (KloostermanCover p a b c) RatFunc.X *
      kloostermanCoverRoot p a b c) := by
  let x : KloostermanCover p a b c := algebraMap (RatFunc k) _ RatFunc.X
  let y : KloostermanCover p a b c := kloostermanCoverRoot p a b c
  have hp : p=p-1+1 := by have := (Fact.out : p.Prime).pos; omega
  have he : y^p-y=algebraMap k _ a*x+algebraMap k _ b/x+algebraMap k _ c := by
    rw [kloostermanCoverRoot_equation]
    simp only [kloostermanTwistRatFunc,kloostermanRatFunc,map_add,map_mul,map_div₀,
      ←RatFunc.algebraMap_eq_C,←IsScalarTower.algebraMap_apply k (RatFunc k) (KloostermanCover p a b c)]
    rfl
  apply isIntegral_of_pow_eq_linear (Fact.out : p.Prime).one_lt
    (X^(p-1) : k[X]) (C a*X^(p+1)+C b*X^(p-1)+C c*X^p)
  change (x*y)^p=algebraMap k[X] _ (X^(p-1))*(x*y)+
    algebraMap k[X] _ (C a*X^(p+1)+C b*X^(p-1)+C c*X^p)
  have hx : x≠0 := by
    simpa [x] using (algebraMap (RatFunc k) (KloostermanCover p a b c)).injective.ne RatFunc.X_ne_zero
  have hX : algebraMap k[X] (KloostermanCover p a b c) X=x :=
    IsScalarTower.algebraMap_apply k[X] (RatFunc k) _ X
  have hC (d : k) : algebraMap k[X] (KloostermanCover p a b c) (C d)=algebraMap k _ d := by
    rw [←Polynomial.algebraMap_eq,←IsScalarTower.algebraMap_apply k k[X] (KloostermanCover p a b c)]
  simp only [map_add,map_mul,map_pow,hC,hX,mul_pow]
  have hh := congrArg (fun z => x^p*z) he
  rw [mul_sub] at hh
  have hpow : x^p=x^(p-1)*x := (congrArg (fun n : ℕ => x^n) hp).trans (pow_succ x (p-1))
  calc
    x^p*y^p=x^p*y+x^p*(algebraMap k _ a*x+algebraMap k _ b/x+algebraMap k _ c) := by
      linear_combination hh
    _ = _ := by
      rw [pow_succ,hpow]
      field_simp [hx]

/-- The second integral coordinate is X times the distinguished root. -/
def kloostermanIntegralXY : ringOfIntegers k (KloostermanCover p a b c) :=
  ⟨_,kloostermanCover_integral_X_mul_root k p a b c⟩

/-- The integral map sends the integral `XY` to the affine product `x y`. -/
@[simp] theorem kloostermanIntegersToAffine_XY :
    kloostermanIntegersToAffine k p a b c (kloostermanIntegralXY k p a b c)=
      kloostermanAffineX k p a b c*kloostermanAffineY k p a b c := by
  apply kloostermanAffineToCover_injective k (Fact.out : p.Prime).one_lt a b c
  rw [kloostermanIntegersToAffine_coe,map_mul,kloostermanAffineToCover_X,kloostermanAffineToCover_Y]
  rfl

/-- Integral evaluation of `XY` at a point is the product of its coordinates. -/
@[simp] theorem kloostermanIntegralEval_XY (z : KloostermanAffinePoint k p a b c) :
    kloostermanIntegralEval k p a b c z (kloostermanIntegralXY k p a b c)=z.val.1*z.val.2 := by
  simp [kloostermanIntegralEval]

/-- The actual integral evaluation is surjective since it fixes every constant. -/
theorem kloostermanIntegralEval_surjective (z : KloostermanAffinePoint k p a b c) :
    Function.Surjective (kloostermanIntegralEval k p a b c z) := by
  intro r
  exact ⟨algebraMap k _ r,(kloostermanIntegralEval k p a b c z).commutes r⟩

/-- The actual rational-point prime of the polynomial ring of integers. -/
def kloostermanIntegralPointIdeal (z : KloostermanAffinePoint k p a b c) :
    Ideal (ringOfIntegers k (KloostermanCover p a b c)) :=
  RingHom.ker (kloostermanIntegralEval k p a b c z)

/-- The kernel of integral evaluation at an affine point is a maximal ideal. -/
theorem kloostermanIntegralPointIdeal_isMaximal (z : KloostermanAffinePoint k p a b c) :
    (kloostermanIntegralPointIdeal k p a b c z).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (kloostermanIntegralEval_surjective k p a b c z)

/-- The actual residue quotient at the integral point prime is k as a k-algebra. -/
def kloostermanIntegralPointQuotient (z : KloostermanAffinePoint k p a b c) :
    (ringOfIntegers k (KloostermanCover p a b c) ⧸ kloostermanIntegralPointIdeal k p a b c z) ≃ₐ[k] k :=
  Ideal.quotientKerAlgEquivOfSurjective
    (kloostermanIntegralEval_surjective k p a b c z)

/-- X and XY recover the actual unit affine point from its integral evaluation ideal. -/
theorem kloostermanIntegralPointIdeal_injective :
    Function.Injective (kloostermanIntegralPointIdeal k p a b c) := by
  intro z w h
  have he := algHom_eq_of_ker_eq k (kloostermanIntegralEval k p a b c z)
    (kloostermanIntegralEval k p a b c w) h
  have hx := congrArg (fun f => f (kloostermanIntegralX k p a b c)) he
  have hxy := congrArg (fun f => f (kloostermanIntegralXY k p a b c)) he
  simp only [kloostermanIntegralEval_X] at hx
  simp only [kloostermanIntegralEval_XY] at hxy
  apply Subtype.ext
  apply Prod.ext hx
  rw [←hx] at hxy
  exact mul_left_cancel₀ z.property.1 hxy

/-- The integral evaluation prime is nonzero: it contains the nonzero function X-x. -/
theorem kloostermanIntegralPointIdeal_ne_bot (z : KloostermanAffinePoint k p a b c) :
    kloostermanIntegralPointIdeal k p a b c z ≠ ⊥ := by
  intro h
  have hm : kloostermanIntegralX k p a b c - algebraMap k _ z.val.1 ∈
      kloostermanIntegralPointIdeal k p a b c z := by
    change kloostermanIntegralEval k p a b c z (_-_)=0
    simp
  rw [h,Ideal.mem_bot] at hm
  have hcoeff : (X : k[X])=C z.val.1 := by
    apply (algebraMap (RatFunc k) (KloostermanCover p a b c)).injective.comp
      (IsFractionRing.injective k[X] (RatFunc k))
    change algebraMap (RatFunc k) (KloostermanCover p a b c)
        (algebraMap k[X] (RatFunc k) X)=
      algebraMap (RatFunc k) (KloostermanCover p a b c) (algebraMap k[X] (RatFunc k) (C z.val.1))
    rw [←IsScalarTower.algebraMap_apply k[X] (RatFunc k) (KloostermanCover p a b c),
      ←IsScalarTower.algebraMap_apply k[X] (RatFunc k) (KloostermanCover p a b c)]
    have hh := congrArg (fun r : ringOfIntegers k (KloostermanCover p a b c) =>
      (r : KloostermanCover p a b c)) (sub_eq_zero.mp hm)
    change algebraMap k[X] (KloostermanCover p a b c) X=algebraMap k _ z.val.1 at hh
    rw [←Polynomial.algebraMap_eq,←IsScalarTower.algebraMap_apply k k[X] (KloostermanCover p a b c)]
    exact hh
  exact Polynomial.X_ne_C z.val.1 hcoeff

end
end ChowlaAndTwinPrimeOverFqT
