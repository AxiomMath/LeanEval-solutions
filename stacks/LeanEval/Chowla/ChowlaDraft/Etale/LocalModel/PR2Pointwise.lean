module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.PR2ProjectionPlumbing

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Objectwise projection formula for `Rf_!` on `D⁺` over `ZMod ℓ`

The consumers of the projection formula (`PR2Assembly.lean`, `KunnethVanishing.lean`) only use it
objectwise. This objectwise version is assembled from the natural comparison isomorphisms of
`PR2ProjectionPlumbing.lean` and the objectwise Stacks 0GL5 isomorphism
(`isIso_derivedLowerShriekUnboundedTensorMap`); unlike the functor version it does not need the
naturality of the 0GL5 map.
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

/-- **Projection formula for `Rf_!` on `D⁺` over `ZMod ℓ`, objectwise** (Stacks 0GL5 restricted to
`D⁺`, with `- ⊗ N` exact): `Rf_!(E ⊗ f⁻¹N) ≅ Rf_! E ⊗ N`. -/
theorem nonempty_derivedLowerShriek_tensorRight_obj_iso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [CompactSpace Y] [QuasiSeparatedSpace Y] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (j : CompactificationOf (Over.mk f)) (N : EtaleModules.{u, 0} (ZMod ℓ) Y)
    (hN : IsExactTensorRight (ZMod ℓ) N)
    (hfN : IsExactTensorRight (ZMod ℓ) ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) f).obj N))
    (E : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod ℓ) X)) :
    Nonempty ((derivedLowerShriek.{u, 0} f j (ZMod ℓ)).obj
        ((etaleModuleDerivedTensorRight (ZMod ℓ) _ hfN).obj E) ≅
      (etaleModuleDerivedTensorRight (ZMod ℓ) N hN).obj
        ((derivedLowerShriek.{u, 0} f j (ZMod ℓ)).obj E)) := by
  obtain ⟨B⟩ := nonempty_derivedLowerShriek_ιIso (ℓ := ℓ) f j
  obtain ⟨CX⟩ := nonempty_tensorRight_ιIso (ℓ := ℓ) _ hfN
  obtain ⟨CY⟩ := nonempty_tensorRight_ιIso (ℓ := ℓ) N hN
  obtain ⟨D⟩ := nonempty_inverseImage_single_iso (ℓ := ℓ) f N
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : QuasiSeparatedSpace X := ChowlaDraft.quasiSeparatedSpace_of_isSeparated_hom f
  have h0GL5 := (isIso_derivedLowerShriekUnboundedTensorMap (ZMod ℓ) ℓ (Fact.out : ℓ.Prime).pos
    (by simp) f).2 j
  let E' := DerivedCategory.Plus.ι.obj E
  haveI := h0GL5 E' (sheafInD N)
  let τ := asIso (derivedLowerShriekUnboundedTensorMap.{u, 0} (ZMod ℓ) j E' (sheafInD N))
  let key : DerivedCategory.Plus.ι.obj ((derivedLowerShriek.{u, 0} f j (ZMod ℓ)).obj
        ((etaleModuleDerivedTensorRight (ZMod ℓ) _ hfN).obj E)) ≅
      DerivedCategory.Plus.ι.obj ((etaleModuleDerivedTensorRight (ZMod ℓ) N hN).obj
        ((derivedLowerShriek.{u, 0} f j (ZMod ℓ)).obj E)) :=
    (B.app _).symm ≪≫
      (derivedLowerShriekUnbounded.{u, 0} f j (ZMod ℓ)).mapIso (CX.app E) ≪≫
      (derivedLowerShriekUnbounded.{u, 0} f j (ZMod ℓ)).mapIso
        (((etaleDerivedTensor.{u, 0} (ZMod ℓ) X).obj E').mapIso D.symm) ≪≫
      τ.symm ≪≫
      ((etaleDerivedTensor.{u, 0} (ZMod ℓ) Y).flip.obj (sheafInD N)).mapIso (B.app E) ≪≫
      (CY.app _).symm
  exact ⟨DerivedCategory.Plus.ι.preimageIso key⟩

end PR2
end ChowlaDraft
