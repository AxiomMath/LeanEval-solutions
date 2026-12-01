module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KummerAffineEmbedding
public import LeanEval.Chowla.ChowlaDraft.StandardEtaleIntegralClosure

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Normality of the Kummer affine algebra

The localized base is a normal domain with fraction field `k(X)`; the tensor generic fiber is the Kummer function field and integral elements come from the affine algebra.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped TensorProduct
noncomputable section
variable {k ι : Type*} [Field k] [Fintype ι] (D : KummerCoverData k ι)

/-- The localized base is a domain. -/
instance kummerAffineBaseIsDomain : IsDomain (KummerAffineBase D) :=
  Function.Injective.isDomain (kummerAffineBaseToRatFunc D) (kummerAffineBaseToRatFunc_injective D)

/-- The rational function field is an algebra over the localized base. -/
instance kummerAffineBaseRatFuncAlgebra : Algebra (KummerAffineBase D) (RatFunc k) :=
  (kummerAffineBaseToRatFunc D).toRingHom.toAlgebra

/-- Compatibility of the algebra structures with `k[X]`. -/
instance kummerAffineBaseRatFuncTower : IsScalarTower k[X] (KummerAffineBase D) (RatFunc k) := by
  apply IsScalarTower.of_algebraMap_eq
  intro f
  change algebraMap k[X] (RatFunc k) f = kummerAffineBaseToRatFunc D (algebraMap k[X] (KummerAffineBase D) f)
  simp [kummerAffineBaseToRatFunc,IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]

/-- Compatibility of the algebra structures with the constants `k`. -/
instance kummerAffineBaseRatFuncConstantTower : IsScalarTower k (KummerAffineBase D) (RatFunc k) :=
  IsScalarTower.of_algebraMap_eq fun x => ((kummerAffineBaseToRatFunc D).commutes x).symm

/-- `k(X)` is the fraction field of the localized base. -/
instance kummerAffineBaseRatFuncFractionRing : IsFractionRing (KummerAffineBase D) (RatFunc k) :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers D.rhsPolynomial) (KummerAffineBase D) (RatFunc k)

/-- The localized base is integrally closed. -/
instance kummerAffineBaseIsIntegrallyClosed : IsIntegrallyClosed (KummerAffineBase D) :=
  isIntegrallyClosed_of_isLocalization (KummerAffineBase D) (Submonoid.powers D.rhsPolynomial)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (kummer_rhsPolynomial_ne_zero D)))

/-- The actual localized base is integrally closed in its rational function field. -/
theorem kummerAffineBase_integralClosure_eq_bot :
    integralClosure (KummerAffineBase D) (RatFunc k)=⊥ :=
  IsIntegrallyClosedIn.integralClosure_eq_bot _ _

/-- Every integral element of the genuine tensor generic fiber comes from the coordinate algebra. -/
theorem kummerAffine_integral_generic_fiber
    {x : KummerAffineCoordinate D ⊗[KummerAffineBase D] RatFunc k}
    (hx : IsIntegral (KummerAffineCoordinate D) x) :
    ∃ s : KummerAffineCoordinate D,
      algebraMap (KummerAffineCoordinate D)
        (KummerAffineCoordinate D ⊗[KummerAffineBase D] RatFunc k) s=x := by
  let : Algebra.IsStandardEtale (KummerAffineBase D) (KummerAffineCoordinate D) :=
    (kummerAffineCoordinate_finite_etale D).2.2.2
  exact standardEtale_integral_baseChange_exists (kummerAffineBase_integralClosure_eq_bot D) hx

/-- The localized base acts on the Kummer cover through `k(X)`. -/
instance kummerAffineBaseCoverAlgebra : Algebra (KummerAffineBase D) (KummerCover D) :=
  Algebra.compHom (KummerCover D) (algebraMap (KummerAffineBase D) (RatFunc k))

/-- The cover algebra structure is compatible with the tower over `k(X)`. -/
instance kummerAffineBaseCoverTower : IsScalarTower (KummerAffineBase D) (RatFunc k) (KummerCover D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The actual tensor generic fiber is the actual Kummer function field. -/
def kummerAffineGenericEquiv :
    RatFunc k ⊗[KummerAffineBase D] KummerAffineCoordinate D ≃ₐ[RatFunc k] KummerCover D := by
  let f := X^D.m-C (kummerAffineBaseRHS D)
  let q := f.map (Algebra.TensorProduct.includeRight :
    KummerAffineBase D →ₐ[KummerAffineBase D] RatFunc k ⊗[KummerAffineBase D] KummerAffineBase D).toRingHom
  let e := Algebra.TensorProduct.rid (KummerAffineBase D) (RatFunc k) (RatFunc k)
  refine (AdjoinRoot.tensorAlgEquiv f q rfl).trans (AdjoinRoot.mapAlgEquiv e q D.polynomial ?_)
  apply Associated.of_eq
  change (f.map _).map _ = _
  rw [Polynomial.map_map]
  convert map_kummerAffinePolynomial D using 1
  congr 1
  ext x
  simp [e,Algebra.smul_def]
  rfl

/-- The generic equivalence agrees with the actual coefficient inclusion. -/
@[simp] theorem kummerAffineGenericEquiv_of (x : KummerAffineBase D) :
    kummerAffineGenericEquiv D
      (1 ⊗ₜ AdjoinRoot.of (X^D.m-C (kummerAffineBaseRHS D)) x) =
    AdjoinRoot.of D.polynomial (kummerAffineBaseToRatFunc D x) := by
  unfold kummerAffineGenericEquiv
  rw [AlgEquiv.trans_apply,AdjoinRoot.tensorAlgEquiv_of,AdjoinRoot.coe_mapAlgEquiv,
    AdjoinRoot.map_of]
  simp [Algebra.smul_def]
  rfl

/-- The generic equivalence sends the actual root to the distinguished field root. -/
@[simp] theorem kummerAffineGenericEquiv_root :
    kummerAffineGenericEquiv D
      (1 ⊗ₜ AdjoinRoot.root (X^D.m-C (kummerAffineBaseRHS D))) = AdjoinRoot.root D.polynomial := by
  unfold kummerAffineGenericEquiv
  rw [AlgEquiv.trans_apply,AdjoinRoot.tensorAlgEquiv_root,AdjoinRoot.coe_mapAlgEquiv,
    AdjoinRoot.map_root]

private theorem kummerAffineToCover_of (x : KummerAffineBase D) :
    kummerAffineToCover D (AdjoinRoot.of (X^D.m-C (kummerAffineBaseRHS D)) x) =
      AdjoinRoot.of D.polynomial (kummerAffineBaseToRatFunc D x) :=
  AdjoinRoot.map_of _ _ _ (by rw [map_kummerAffinePolynomial]) x

private theorem kummerAffineGenericEquiv_coefficients :
    ((kummerAffineGenericEquiv D).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom).comp
        (AdjoinRoot.of (X^D.m-C (kummerAffineBaseRHS D))) =
    (kummerAffineToCover D).toRingHom.comp
        (AdjoinRoot.of (X^D.m-C (kummerAffineBaseRHS D))) := by
  ext x
  exact (kummerAffineGenericEquiv_of D x).trans (kummerAffineToCover_of D x).symm

private theorem kummerAffineGenericEquiv_roots :
    ((kummerAffineGenericEquiv D).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom)
        (AdjoinRoot.root (X^D.m-C (kummerAffineBaseRHS D))) =
    (kummerAffineToCover D).toRingHom
        (AdjoinRoot.root (X^D.m-C (kummerAffineBaseRHS D))) :=
  (kummerAffineGenericEquiv_root D).trans (kummerAffineToCover_Y D).symm

/-- The generic-fiber equivalence agrees with the inclusion of the affine coordinate algebra. -/
@[simp] theorem kummerAffineGenericEquiv_include (z : KummerAffineCoordinate D) :
    kummerAffineGenericEquiv D (1 ⊗ₜ z)=kummerAffineToCover D z := by
  have h : (kummerAffineGenericEquiv D).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom = (kummerAffineToCover D).toRingHom :=
    AdjoinRoot.ringHom_ext (kummerAffineGenericEquiv_coefficients D)
      (kummerAffineGenericEquiv_roots D)
  exact RingHom.congr_fun h z

/-- Every cover element integral over the localized base has an actual coordinate preimage. -/
theorem kummerCover_integral_exists {x : KummerCover D} (hx : IsIntegral (KummerAffineBase D) x) :
    ∃ z : KummerAffineCoordinate D, kummerAffineToCover D z=x := by
  let e := (Algebra.TensorProduct.comm (KummerAffineBase D)
    (KummerAffineCoordinate D) (RatFunc k)).trans
      (@AlgEquiv.restrictScalars (KummerAffineBase D) (RatFunc k) _ (KummerCover D)
        _ _ _ _ _ _ _ _ _ _ (kummerAffineBaseCoverTower D) (kummerAffineGenericEquiv D))
  have he : IsIntegral (KummerAffineBase D) (e.symm x) := by
    apply IsIntegral.map_of_comp_eq (RingHom.id (KummerAffineBase D)) e.symm.toRingHom ?_ hx
    ext r
    exact (e.symm.commutes r).symm
  obtain ⟨z,hz⟩ := kummerAffine_integral_generic_fiber D he.tower_top
  refine ⟨z,?_⟩
  have hh := congrArg e hz
  change kummerAffineGenericEquiv D (1 ⊗ₜ z) = e (e.symm x) at hh
  simpa only [kummerAffineGenericEquiv_include,AlgEquiv.apply_symm_apply] using hh

end
end ChowlaAndTwinPrimeOverFqT
