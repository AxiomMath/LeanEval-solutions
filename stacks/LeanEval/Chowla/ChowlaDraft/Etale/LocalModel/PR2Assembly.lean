module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.IntegralTransform
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProperBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstantCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.TorsionProjectionFormula
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LAdicLevelPoincarePairing
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheaf
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.PR2ProjectionPlumbing
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.PR2Pointwise

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Assembly of the Künneth core `Rpr₂_! pr₂⁻¹F ≅ F[-1] ⊕ F[-2]`

General statement (for `Λ = ZMod ℓ`): for a cartesian square
`X ×_S Y → Y`, `f : X ⟶ S`, `g : Y ⟶ S`, if `Rf_! Λ_X ≅ Λ_S[-1] ⊕ Λ_S[-2]` in `D⁺(S)`, then
`Rf'_! (f'⁻¹ F) ≅ F[-1] ⊕ F[-2]` in `D⁺(Y)` for every étale `ZMod ℓ`-module `F` on `Y`,
where `f' = pullback.snd f g`.

Proof: projection formula `Rf'_!(Λ ⊗ f'⁻¹ F) ≅ Rf'_! Λ ⊗ F`, base change `Rf'_! Λ ≅ g⁻¹ Rf_! Λ`
(with independence of the compactification), additivity and shift-compatibility of `g⁻¹` and `- ⊗ F`.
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

/-- An additive shift-commuting functor carries a decomposition `A ≅ B⟦-1⟧ ⊞ B⟦-2⟧` to
`Φ A ≅ B'⟦-1⟧ ⊞ B'⟦-2⟧` whenever `Φ B ≅ B'`. -/
theorem nonempty_map_iso_biprod_shift {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] [HasShift C ℤ] [HasShift D ℤ] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (Φ : C ⥤ D) [Φ.Additive] [Φ.CommShift ℤ] {A B : C} {B' : D}
    (e : A ≅ B⟦(-1 : ℤ)⟧ ⊞ B⟦(-2 : ℤ)⟧) (c : Φ.obj B ≅ B') :
    Nonempty (Φ.obj A ≅ B'⟦(-1 : ℤ)⟧ ⊞ B'⟦(-2 : ℤ)⟧) := by
  haveI : PreservesFiniteBiproducts Φ := Functor.preservesFiniteBiproductsOfAdditive Φ
  haveI : PreservesBinaryBiproducts Φ := preservesBinaryBiproducts_of_preservesBiproducts Φ
  exact ⟨Φ.mapIso e ≪≫ Φ.mapBiprod _ _ ≪≫
    biprod.mapIso (((Φ.commShiftIso (-1 : ℤ)).app B) ≪≫ (shiftFunctor D (-1 : ℤ)).mapIso c)
      (((Φ.commShiftIso (-2 : ℤ)).app B) ≪≫ (shiftFunctor D (-2 : ℤ)).mapIso c)⟩

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The derived tensor functor `- ⊗ N` on `D⁺` of étale `ℤ/ℓ`-modules, for `N` with exact right tensor, is additive. -/
theorem additive_etaleModuleDerivedTensorRight {X : Scheme.{u}} (N : EtaleModules.{u, 0} (ZMod ℓ) X)
    (hN : IsExactTensorRight (ZMod ℓ) N) : (etaleModuleDerivedTensorRight (ZMod ℓ) N hN).Additive := by
  unfold etaleModuleDerivedTensorRight
  haveI := hN.1; haveI := hN.2.1; haveI := hN.2.2
  infer_instance

/-- `- ⊗ N` on `D⁺` commutes with the shift. -/
@[instance_reducible]
noncomputable def commShift_etaleModuleDerivedTensorRight {X : Scheme.{u}}
    (N : EtaleModules.{u, 0} (ZMod ℓ) X) (hN : IsExactTensorRight (ZMod ℓ) N) :
    (etaleModuleDerivedTensorRight (ZMod ℓ) N hN).CommShift ℤ := by
  unfold etaleModuleDerivedTensorRight
  haveI := hN.1; haveI := hN.2.1; haveI := hN.2.2
  infer_instance

/-- Over the field `ZMod ℓ` every étale sheaf of modules is flat, so `- ⊗ N` is exact. -/
theorem isExactTensorRight_zmod {S : Scheme.{u}} (N : EtaleModules.{u, 0} (ZMod ℓ) S) :
    IsExactTensorRight (ZMod ℓ) N :=
  tensorRight_exact_of_flat N fun _ _ _ _ => inferInstance

/-- `M ⊗ - ` / `- ⊗ M` applied to the constant sheaf in degree `0` gives `M` in degree `0`. -/
theorem nonempty_tensorRight_single_constSheaf_iso {S : Scheme.{u}}
    (c : EtaleModules.{u, 0} (ZMod ℓ) S) (hc : Nonempty (c ≅ 𝟙_ _))
    (M : EtaleModules.{u, 0} (ZMod ℓ) S) (hM : IsExactTensorRight (ZMod ℓ) M) :
    Nonempty ((etaleModuleDerivedTensorRight (ZMod ℓ) M hM).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj c) ≅
        (DerivedCategory.Plus.singleFunctor _ 0).obj M) := by
  obtain ⟨e⟩ := hc
  haveI := hM.1; haveI := hM.2.1; haveI := hM.2.2
  let F := MonoidalCategory.tensorRight M
  let e₁ : DerivedCategory.Plus.ι.obj (F.mapDerivedCategoryPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj c)) ≅
      DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj (F.obj c)) :=
    (F.mapDerivedCategorySingleFunctor 0).app c
  exact ⟨DerivedCategory.Plus.ι.preimageIso e₁ ≪≫
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso
      ((tensorRight M).mapIso e ≪≫ (λ_ M))⟩

/-- The constant sheaf `Λ_X` is the monoidal unit of `D⁺`-sheaves. -/
theorem nonempty_constSheaf_iso_unit (X : Scheme.{u}) :
    Nonempty (Kummer.constSheaf ℓ X ≅ 𝟙_ (EtaleModules.{u, 0} (ZMod ℓ) X)) := by
  refine ⟨(constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} (ZMod ℓ))).mapIso ?_⟩
  exact Iso.refl _

/-- **Assembly of the Künneth core.** For a cartesian square `X ×_S Y`, if
`Rf_! Λ_X ≅ Λ_S[-1] ⊞ Λ_S[-2]` in `D⁺(S)` then
`Rf'_!(f'⁻¹ F) ≅ F[-1] ⊞ F[-2]` in `D⁺(Y)`. -/
theorem nonempty_derivedLowerShriek_iso_of_isPullback {S X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (h : Z ⟶ X) (f' : Z ⟶ Y) (sq : IsPullback h f' f g)
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated (f')] [LocallyOfFiniteType (f')]
    [QuasiCompact (f')]
    (j : CompactificationOf (Over.mk f)) (jf : CompactificationOf (Over.mk (f')))
    (hsplit : Nonempty ((derivedLowerShriek.{u, 0} f j (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ X)) ≅
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ S))⟦(-1 : ℤ)⟧ ⊞
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ S))⟦(-2 : ℤ)⟧))
    (F : EtaleModules.{u, 0} (ZMod ℓ) Y) :
    Nonempty ((derivedLowerShriek.{u, 0} (f') jf (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (f')).obj F)) ≅
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦(-1 : ℤ)⟧ ⊞
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦(-2 : ℤ)⟧) := by
  obtain ⟨e⟩ := hsplit
  have hF := isExactTensorRight_zmod (ℓ := ℓ) F
  have hF' := isExactTensorRight_zmod (ℓ := ℓ)
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (f')).obj F)
  obtain ⟨P⟩ := ChowlaDraft.PR2.nonempty_derivedLowerShriek_tensorRight_obj_iso (ℓ := ℓ) (f') jf F
    hF hF' _
  obtain ⟨u⟩ := nonempty_tensorRight_single_constSheaf_iso (ℓ := ℓ)
    (Kummer.constSheaf ℓ Z) (nonempty_constSheaf_iso_unit _)
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (f')).obj F) hF'
  obtain ⟨uY⟩ := nonempty_tensorRight_single_constSheaf_iso (ℓ := ℓ)
    (Kummer.constSheaf ℓ Y) (nonempty_constSheaf_iso_unit _) F hF
  -- base change
  let bc := isoOfIsTorsionPlusι (derivedLowerShriekBaseChangeIso (ZMod ℓ) sq j)
  let ci := isoOfIsTorsionPlusι (derivedLowerShriekCompactificationIso (f')
    (j.baseChange sq) jf (ZMod ℓ))
  obtain ⟨c1⟩ := nonempty_inverseImage_singleFunctor_constantSheaf_iso (Λ := ZMod ℓ)
    (X := X) (Y := Z) (h)
    (M := ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))
    (K := (DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ X))
    ⟨Iso.refl _⟩
  obtain ⟨c2⟩ := nonempty_inverseImage_singleFunctor_constantSheaf_iso (Λ := ZMod ℓ)
    (X := S) (Y := Y) g
    (M := ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))
    (K := (DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ S))
    ⟨Iso.refl _⟩
  -- `Rf'_!(Λ) ≅ g⁻¹ Rf_! Λ`
  let B1 : (derivedLowerShriek.{u, 0} (f') jf (ZMod ℓ)).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ Z)) ≅
      (etaleModuleDerivedInverseImagePlus.{u, 0} (ZMod ℓ) g).obj
        ((derivedLowerShriek.{u, 0} f j (ZMod ℓ)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ X))) :=
    ((ci.app _).symm ≪≫
      (derivedLowerShriek.{u, 0} (f') (j.baseChange sq) (ZMod ℓ)).mapIso c1.symm
        ≪≫ (bc.app _).symm)
  obtain ⟨e2⟩ := nonempty_map_iso_biprod_shift
    (etaleModuleDerivedInverseImagePlus.{u, 0} (ZMod ℓ) g) e c2
  haveI := additive_etaleModuleDerivedTensorRight (ℓ := ℓ) F hF
  letI := commShift_etaleModuleDerivedTensorRight (ℓ := ℓ) F hF
  obtain ⟨e3⟩ := nonempty_map_iso_biprod_shift
    (etaleModuleDerivedTensorRight (ZMod ℓ) F hF) (B1 ≪≫ e2) uY
  exact ⟨(derivedLowerShriek.{u, 0} (f') jf (ZMod ℓ)).mapIso u.symm ≪≫
    P ≪≫ e3⟩


/-- **Assembly of the Künneth core.** For a cartesian square `X ×_S Y`, if
`Rf_! Λ_X ≅ Λ_S[-1] ⊞ Λ_S[-2]` in `D⁺(S)` then
`Rf'_!(f'⁻¹ F) ≅ F[-1] ⊞ F[-2]` in `D⁺(Y)`, `f' = pullback.snd f g`. -/
theorem nonempty_derivedLowerShriek_snd_iso_of_split {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated (pullback.snd f g)] [LocallyOfFiniteType (pullback.snd f g)]
    [QuasiCompact (pullback.snd f g)]
    (j : CompactificationOf (Over.mk f)) (jf : CompactificationOf (Over.mk (pullback.snd f g)))
    (hsplit : Nonempty ((derivedLowerShriek.{u, 0} f j (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ X)) ≅
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ S))⟦(-1 : ℤ)⟧ ⊞
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.constSheaf ℓ S))⟦(-2 : ℤ)⟧))
    (F : EtaleModules.{u, 0} (ZMod ℓ) Y) :
    Nonempty ((derivedLowerShriek.{u, 0} (pullback.snd f g) jf (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (pullback.snd f g)).obj F)) ≅
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦(-1 : ℤ)⟧ ⊞
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦(-2 : ℤ)⟧) :=
  nonempty_derivedLowerShriek_iso_of_isPullback f g _ _ (IsPullback.of_hasPullback f g) j jf hsplit F

end PR2
end ChowlaDraft
