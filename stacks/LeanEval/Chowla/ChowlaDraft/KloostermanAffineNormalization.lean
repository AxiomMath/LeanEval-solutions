module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.KloostermanAffineEmbedding
public import LeanEval.Chowla.ChowlaDraft.StandardEtaleIntegralClosure

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Normality of the Kloosterman affine algebra

The punctured-line coefficient ring is a normal domain with fraction field `k(X)`; the generic fiber of the Kloosterman affine algebra is the cover field, and its integral closure is the affine algebra itself.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped TensorProduct
noncomputable section
variable (k : Type*) [Field k]

/-- The actual localized coefficient ring is a domain. -/
instance unitAffineBaseIsDomain : IsDomain (UnitAffineBase k) :=
  Function.Injective.isDomain (unitAffineToRatFunc k) (unitAffineToRatFunc_injective k)

/-- The actual inclusion equips rational functions with their localized coefficient algebra. -/
instance unitAffineBaseRatFuncAlgebra : Algebra (UnitAffineBase k) (RatFunc k) :=
  (unitAffineToRatFunc k).toRingHom.toAlgebra

/-- The rational-function algebra structure is compatible with the polynomial ring action. -/
instance unitAffineBaseRatFuncTower : IsScalarTower k[X] (UnitAffineBase k) (RatFunc k) := by
  apply IsScalarTower.of_algebraMap_eq
  intro f
  change algebraMap k[X] (RatFunc k) f = unitAffineToRatFunc k (algebraMap k[X] (UnitAffineBase k) f)
  simp [unitAffineToRatFunc,IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]

/-- The rational-function algebra structure is compatible with the constants. -/
instance unitAffineBaseRatFuncConstantTower : IsScalarTower k (UnitAffineBase k) (RatFunc k) :=
  IsScalarTower.of_algebraMap_eq fun x => ((unitAffineToRatFunc k).commutes x).symm

/-- The rational-function field is the actual fraction field of the unit-line coefficient ring. -/
instance unitAffineBaseRatFuncFractionRing : IsFractionRing (UnitAffineBase k) (RatFunc k) :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers (X : k[X])) (UnitAffineBase k) (RatFunc k)

/-- Localization preserves the actual normality of the polynomial coefficient ring. -/
instance unitAffineBaseIsIntegrallyClosed : IsIntegrallyClosed (UnitAffineBase k) :=
  isIntegrallyClosed_of_isLocalization (UnitAffineBase k) (Submonoid.powers (X : k[X]))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr X_ne_zero))

/-- Rational functions integral over the unit-line ring already lie in that ring. -/
theorem unitAffineBase_integralClosure_eq_bot :
    integralClosure (UnitAffineBase k) (RatFunc k)=⊥ :=
  IsIntegrallyClosedIn.integralClosure_eq_bot _ _

/-- Every integral element of the actual generic fiber comes from the affine coordinate ring. -/
theorem kloostermanAffine_integral_generic_fiber {p : ℕ} (hp : 1< p) [CharP k p]
    (a b c : k) {x : KloostermanAffineAlgebra k p a b c ⊗[UnitAffineBase k] RatFunc k}
    (hx : IsIntegral (KloostermanAffineAlgebra k p a b c) x) :
    ∃ s : KloostermanAffineAlgebra k p a b c,
      algebraMap (KloostermanAffineAlgebra k p a b c)
        (KloostermanAffineAlgebra k p a b c ⊗[UnitAffineBase k] RatFunc k) s=x := by
  let : Algebra.IsStandardEtale (UnitAffineBase k) (KloostermanAffineAlgebra k p a b c) :=
    (kloostermanAffineAlgebra_finite_etale k hp a b c).2.2.2
  exact standardEtale_integral_baseChange_exists (unitAffineBase_integralClosure_eq_bot k) hx

/-- The unit-line coefficient ring acts on the Kloosterman cover through `k(X)`. -/
instance unitAffineBaseCoverAlgebra (p : ℕ) (a b c : k) :
    Algebra (UnitAffineBase k) (KloostermanCover p a b c) :=
  Algebra.compHom (KloostermanCover p a b c) (algebraMap (UnitAffineBase k) (RatFunc k))

/-- The cover algebra structure is compatible with the tower over `k(X)`. -/
instance unitAffineBaseCoverTower (p : ℕ) (a b c : k) :
    IsScalarTower (UnitAffineBase k) (RatFunc k) (KloostermanCover p a b c) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The actual tensor generic fiber is the defining root quotient over rational functions. -/
def kloostermanAffineGenericEquiv (p : ℕ) (a b c : k) :
    RatFunc k ⊗[UnitAffineBase k] KloostermanAffineAlgebra k p a b c ≃ₐ[RatFunc k]
      KloostermanCover p a b c := by
  let f := affineASPolynomial (UnitAffineBase k) p (unitAffineRHS k a b c)
  let q := f.map (Algebra.TensorProduct.includeRight :
    UnitAffineBase k →ₐ[UnitAffineBase k] RatFunc k ⊗[UnitAffineBase k] UnitAffineBase k).toRingHom
  let e := Algebra.TensorProduct.rid (UnitAffineBase k) (RatFunc k) (RatFunc k)
  refine (AdjoinRoot.tensorAlgEquiv f q rfl).trans (AdjoinRoot.mapAlgEquiv e q
    (artinSchreierPolynomial p (kloostermanTwistRatFunc a b c)) ?_)
  apply Associated.of_eq
  change (f.map _).map _ = _
  rw [Polynomial.map_map]
  convert map_unitAffineASPolynomial k p a b c using 1
  congr 1
  ext x
  simp [e,Algebra.smul_def]
  rfl

/-- The generic-fiber equivalence agrees with the inclusion of the affine algebra. -/
@[simp] theorem kloostermanAffineGenericEquiv_include (p : ℕ) (a b c : k)
    (z : KloostermanAffineAlgebra k p a b c) :
    kloostermanAffineGenericEquiv k p a b c (1 ⊗ₜ z)=kloostermanAffineToCover k p a b c z := by
  have h : (kloostermanAffineGenericEquiv k p a b c).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom =
      (kloostermanAffineToCover k p a b c).toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · ext x
      change kloostermanAffineGenericEquiv k p a b c (1 ⊗ₜ AdjoinRoot.of _ x) =
        AdjoinRoot.map (unitAffineToRatFunc k)
          (affineASPolynomial (UnitAffineBase k) p (unitAffineRHS k a b c))
          (artinSchreierPolynomial p (kloostermanTwistRatFunc a b c))
          (by rw [map_unitAffineASPolynomial]) (AdjoinRoot.of _ x)
      rw [AdjoinRoot.map_of]
      unfold kloostermanAffineGenericEquiv
      rw [AlgEquiv.trans_apply,AdjoinRoot.tensorAlgEquiv_of,AdjoinRoot.coe_mapAlgEquiv,
        AdjoinRoot.map_of]
      simp [Algebra.smul_def]
      rfl
    · change kloostermanAffineGenericEquiv k p a b c (1 ⊗ₜ AdjoinRoot.root _) =
        AdjoinRoot.map (unitAffineToRatFunc k)
          (affineASPolynomial (UnitAffineBase k) p (unitAffineRHS k a b c))
          (artinSchreierPolynomial p (kloostermanTwistRatFunc a b c))
          (by rw [map_unitAffineASPolynomial]) (AdjoinRoot.root _)
      rw [AdjoinRoot.map_root]
      unfold kloostermanAffineGenericEquiv
      rw [AlgEquiv.trans_apply,AdjoinRoot.tensorAlgEquiv_root,AdjoinRoot.coe_mapAlgEquiv,
        AdjoinRoot.map_root]
  exact RingHom.congr_fun h z

/-- Actual cover elements integral over the unit-line ring lie in the actual affine ring. -/
theorem kloostermanCover_integral_exists {p : ℕ} (hp : 1< p) [CharP k p]
    (a b c : k) {x : KloostermanCover p a b c} (hx : IsIntegral (UnitAffineBase k) x) :
    ∃ z : KloostermanAffineAlgebra k p a b c, kloostermanAffineToCover k p a b c z=x := by
  let e := (Algebra.TensorProduct.comm (UnitAffineBase k)
    (KloostermanAffineAlgebra k p a b c) (RatFunc k)).trans
      (@AlgEquiv.restrictScalars (UnitAffineBase k) (RatFunc k) _ (KloostermanCover p a b c)
        _ _ _ _ _ _ _ _ _ _ (unitAffineBaseCoverTower k p a b c) (kloostermanAffineGenericEquiv k p a b c))
  have he : IsIntegral (UnitAffineBase k) (e.symm x) := by
    apply IsIntegral.map_of_comp_eq (RingHom.id (UnitAffineBase k)) e.symm.toRingHom ?_ hx
    ext r
    exact (e.symm.commutes r).symm
  obtain ⟨z,hz⟩ := kloostermanAffine_integral_generic_fiber k hp a b c he.tower_top
  refine ⟨z,?_⟩
  have hh := congrArg e hz
  change kloostermanAffineGenericEquiv k p a b c (1 ⊗ₜ z) = e (e.symm x) at hh
  simpa only [kloostermanAffineGenericEquiv_include,AlgEquiv.apply_symm_apply] using hh

end
end ChowlaAndTwinPrimeOverFqT
