module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.QuasiSeparatedAux
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.PR2EtaleModulesTensor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.IntegralTransform
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.TorsionProjectionFormula
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.FullConstructible
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.FlatRightFactorDerived

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Plumbing `D⁺` ↔ `D` for the projection formula of `Rf_!` (Stacks 0GL5)

Stacks 0GL5 (`isIso_derivedLowerShriekUnboundedTensorMap`) is stated on the unbounded derived
categories and only objectwise. This file isolates the three comparison statements needed to
deduce the natural projection isomorphism on `D⁺` for a sheaf `N` with `- ⊗ N` exact:

* `nonempty_derivedLowerShriek_ιIso`: `ι ⋙ Rf_!ᵘⁿᵇ ≅ Rf_! ⋙ ι` (natural);
* `nonempty_tensorRight_ιIso`: `(- ⊗ N) ⋙ ι ≅ ι ⋙ (- ⊗^L N[0])`;
* `nonempty_inverseImage_single_iso`: `f⁻¹ (N[0]) ≅ (f⁻¹N)[0]` in `D(X)`.

-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  MonoidalCategory

universe u

namespace ChowlaDraft
namespace PR2

attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory
  isMonoidal_W_etaleModules etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- `N` placed in degree `0`, as an object of `D(Y_étale)`. -/
noncomputable abbrev sheafInD {Y : Scheme.{u}} (N : EtaleModules.{u, 0} (ZMod ℓ) Y) :
    DerivedCategory (EtaleModules.{u, 0} (ZMod ℓ) Y) :=
  DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj N)

/-- `Rf_!` on `D⁺` is `Rf_!` on `D` (natural). -/
theorem nonempty_derivedLowerShriek_ιIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (j : CompactificationOf (Over.mk f)) :
    Nonempty (DerivedCategory.Plus.ι ⋙ derivedLowerShriekUnbounded.{u, 0} f j (ZMod ℓ) ≅
      derivedLowerShriek.{u, 0} f j (ZMod ℓ) ⋙ DerivedCategory.Plus.ι) := by
  let F := etaleModuleDirectImage.{u, 0} (ZMod ℓ) j.toBase
  let RF := etaleModuleDerivedDirectImageUnbounded.{u, 0} (ZMod ℓ) j.toBase
  let α := Stacks.Injectives.KInjectiveResolution.homotopyCategoryUnit F RF
    (etaleModuleDerivedDirectImageUnboundedUnit.{u, 0} (ZMod ℓ) j.toBase)
  let J := etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) j.immersion
  let e₁ := Functor.boundedDerivedIso F RF α
    (Stacks.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _)
  let e₂ : DerivedCategory.Plus.ι ⋙
        etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} (ZMod ℓ) j.immersion ≅
      etaleModuleDerivedExtensionByZero.{u, 0} (ZMod ℓ) j.immersion ⋙ DerivedCategory.Plus.ι :=
    Functor.isoWhiskerLeft _ (etaleModuleDerivedExtensionByZeroUnboundedIso.{u, 0} (ZMod ℓ)
      j.immersion) ≪≫
    (Functor.isoWhiskerRight J.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus
      DerivedCategory.Plus.ι).symm
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₂ RF ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₁.symm ≪≫
    (Functor.associator _ _ _).symm⟩

section TensorRight

/-- If `- ⊗ N` is exact, then `ΦN` is a flat module over the constant ringed site, and
`- ⊗_R ΦN` is exact (additive, preserves finite limits and colimits). -/
theorem isFlat_etaleModulesEquivalence_of_isExactTensorRight {Y : Scheme.{u}}
    (N : EtaleModules.{u, 0} (ZMod ℓ) Y) (hN : IsExactTensorRight (ZMod ℓ) N) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u + 1, u + 1, u + 1, u + 1}
        (O := (etaleRingedSite.{u, 0} (ZMod ℓ) Y).O)
        ((etaleModulesEquivalence.{u, 0} (ZMod ℓ) Y).functor.obj N) ∧
      (Stacks.DerivedTensor.RingedSite.flatTwist (etaleRingedSite.{u, 0} (ZMod ℓ) Y).O
        ((etaleModulesEquivalence.{u, 0} (ZMod ℓ) Y).functor.obj N)).Additive ∧
      PreservesFiniteLimits (Stacks.DerivedTensor.RingedSite.flatTwist
        (etaleRingedSite.{u, 0} (ZMod ℓ) Y).O
        ((etaleModulesEquivalence.{u, 0} (ZMod ℓ) Y).functor.obj N)) ∧
      PreservesFiniteColimits (Stacks.DerivedTensor.RingedSite.flatTwist
        (etaleRingedSite.{u, 0} (ZMod ℓ) Y).O
        ((etaleModulesEquivalence.{u, 0} (ZMod ℓ) Y).functor.obj N)) := by
  obtain ⟨S1⟩ := nonempty_etaleModulesEquivalence_tensorRightIso (ℓ := ℓ) N
  obtain ⟨hA, hL, hC⟩ := hN
  let e := etaleModulesEquivalence.{u, 0} (ZMod ℓ) Y
  let T := Stacks.DerivedTensor.RingedSite.flatTwist (etaleRingedSite.{u, 0} (ZMod ℓ) Y).O
    (e.functor.obj N)
  have iso : T ≅ e.inverse ⋙ MonoidalCategory.tensorRight N ⋙ e.functor :=
    (Functor.leftUnitor T).symm ≪≫ Functor.isoWhiskerRight e.counitIso.symm T ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.inverse S1.symm
  have hL' : PreservesFiniteLimits T :=
    haveI : PreservesFiniteLimits (e.inverse ⋙ MonoidalCategory.tensorRight N ⋙ e.functor) := by
      infer_instance
    preservesFiniteLimits_of_natIso iso.symm
  have hC' : PreservesFiniteColimits T :=
    haveI : PreservesFiniteColimits (e.inverse ⋙ MonoidalCategory.tensorRight N ⋙ e.functor) := by
      infer_instance
    preservesFiniteColimits_of_natIso iso.symm
  have hA' : T.Additive := by
    haveI : (e.inverse ⋙ MonoidalCategory.tensorRight N ⋙ e.functor).Additive := by
      infer_instance
    exact Functor.additive_of_iso iso.symm
  exact ⟨⟨hL', hC'⟩, hA', hL', hC'⟩

open Stacks.DerivedTensor.RingedSite in
/-- For `- ⊗ N` exact, `- ⊗ N` on `D` is `- ⊗^L N[0]` (natural), on the unbounded derived
category. -/
theorem nonempty_mapDerivedCategory_tensorRight_iso {Y : Scheme.{u}}
    (N : EtaleModules.{u, 0} (ZMod ℓ) Y) (hN : IsExactTensorRight (ZMod ℓ) N) :
    Nonempty (haveI := hN.1; haveI := hN.2.1; haveI := hN.2.2
      (MonoidalCategory.tensorRight N).mapDerivedCategory ≅
      (etaleDerivedTensor.{u, 0} (ZMod ℓ) Y).flip.obj (sheafInD N)) := by
  obtain ⟨S1⟩ := nonempty_etaleModulesEquivalence_tensorRightIso (ℓ := ℓ) N
  obtain ⟨hF, hA, hL, hC⟩ := isFlat_etaleModulesEquivalence_of_isExactTensorRight N hN
  haveI := hN.1; haveI := hN.2.1; haveI := hN.2.2
  letI : HasDerivedCategory (EtaleRingedModules.{u, 0} (ZMod ℓ) Y) :=
    HasDerivedCategory.standard _
  let Φ := (etaleModulesEquivalence.{u, 0} (ZMod ℓ) Y).functor
  let R := (etaleRingedSite.{u, 0} (ZMod ℓ) Y).O
  -- `Φ.mapDerivedCategory` transports `- ⊗ N` to `- ⊗_R ΦN`
  let W : (MonoidalCategory.tensorRight N).mapDerivedCategory ⋙ Φ.mapDerivedCategory ≅
      Φ.mapDerivedCategory ⋙ (flatTwist R (Φ.obj N)).mapDerivedCategory :=
    (Dualizing.mapDerivedCategoryComp (MonoidalCategory.tensorRight N) Φ).symm ≪≫
      Dualizing.mapDerivedCategoryNatIso _ _ S1 ≪≫
      (Dualizing.mapDerivedCategoryComp Φ (flatTwist R (Φ.obj N)))
  let T := canonicalDerivedTensorProduct R
  let FN : (flatTwist R (Φ.obj N)).mapDerivedCategory ≅
      T.tensor.flip.obj (DerivedCategory.Q.obj (singleC R (Φ.obj N))) :=
    flatTwistNatIso R T (Φ.obj N) hF (hAdd := hA) (hLim := hL) (hColim := hC)
  let J : DerivedCategory.Q.obj (singleC R (Φ.obj N)) ≅
      Φ.mapDerivedCategory.obj (sheafInD N) :=
    ((DerivedCategory.singleFunctorIsoCompQ (EtaleRingedModules.{u, 0} (ZMod ℓ) Y) 0).app
        (Φ.obj N)).symm ≪≫
      ((Φ.mapDerivedCategorySingleFunctor 0).app N).symm ≪≫
      Φ.mapDerivedCategory.mapIso ((DerivedCategory.Plus.singleFunctorιIso _ 0).app N).symm
  let e := etaleDerivedEquivalence.{u, 0} (ZMod ℓ) Y
  exact ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ e.unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight W e.inverse ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft Φ.mapDerivedCategory
      (FN ≪≫ T.tensor.flip.mapIso J)) e.inverse ≪≫ Functor.associator _ _ _⟩

end TensorRight

/-- For `- ⊗ N` exact, `- ⊗ N` on `D⁺` is `- ⊗^L N[0]` on `D` (natural). -/
theorem nonempty_tensorRight_ιIso {Y : Scheme.{u}} (N : EtaleModules.{u, 0} (ZMod ℓ) Y)
    (hN : IsExactTensorRight (ZMod ℓ) N) :
    Nonempty (etaleModuleDerivedTensorRight (ZMod ℓ) N hN ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ (etaleDerivedTensor.{u, 0} (ZMod ℓ) Y).flip.obj (sheafInD N)) := by
  obtain ⟨e⟩ := nonempty_mapDerivedCategory_tensorRight_iso N hN
  haveI := hN.1; haveI := hN.2.1; haveI := hN.2.2
  exact ⟨DerivedCategory.TStructure.t.plus.liftCompιIso _ _ ≪≫
    Functor.isoWhiskerLeft DerivedCategory.Plus.ι e⟩

/-- `f⁻¹ (N[0]) ≅ (f⁻¹N)[0]` for the (exact) inverse image. -/
theorem nonempty_inverseImage_single_iso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (N : EtaleModules.{u, 0} (ZMod ℓ) Y) :
    Nonempty ((etaleModuleDerivedInverseImage.{u, 0} (ZMod ℓ) f).obj (sheafInD N) ≅
      sheafInD ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) f).obj N)) := by
  exact ⟨((etaleModuleDerivedInverseImage.{u, 0} (ZMod ℓ) f).mapIso
      ((DerivedCategory.Plus.singleFunctorιIso _ 0).app N)) ≪≫
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) f).mapDerivedCategorySingleFunctor 0).app N ≪≫
    ((DerivedCategory.Plus.singleFunctorιIso (EtaleModules.{u, 0} (ZMod ℓ) X) 0).app
      ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) f).obj N)).symm⟩

end PR2
end ChowlaDraft
