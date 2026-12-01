module

public import LeanEval.Chowla.Weil.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenClosedTriangle
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSchemeIsoTransport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperFrobeniusLeray

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Compactly supported excision

For `X = U ⊔ Z` (open `U`, closed `Z`) separated of finite type over a field `k`, `L` an
`ℓ`-torsion étale sheaf on `X`:  `H^j_c(X, L) = 0` and `H^{j-1}_c(Z, L|_Z) = 0` imply
`H^j_c(U, L|_U) = 0`.  This is the long exact sequence of the open-closed triangle
`R(f∘j)_!(j⁻¹L) → Rf_! L → R(f∘i)_!(i⁻¹L)` (Stacks 0GKP) after `RΓ(Spec k, -)`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Pretriangulated AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

/-- `F ↦ (F[0])` through bounded below complexes is the single functor into `D⁺`
(copied from Weil `DerivedLowerShriek/HomologySequence`, where it is private). -/
private def singlePlusCompQIso (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C] :
    singlePlus C ⋙ DerivedCategory.Plus.Q ≅ DerivedCategory.Plus.singleFunctor C 0 :=
  ((ObjectProperty.fullyFaithfulι
      (DerivedCategory.TStructure.t (C := C)).plus).whiskeringRight _).preimageIso
    (((SingleFunctors.evaluation C (DerivedCategory C) (0 : ℤ)).mapIso
      (DerivedCategory.singleFunctorsPostcompQIso C)).symm)

/-- Independence of `H^n_c` of the compactification. -/
def compactCohomologyCompactificationIso (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
    {V : Scheme.{u}} (fV : V ⟶ Spec (.of k))
    [LocallyOfFiniteType fV] [QuasiCompact fV] [IsSeparated fV]
    (c₁ c₂ : CompactificationOf (Over.mk fV))
    (M : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod ℓ) V)) (n : ℤ) :
    (compactlySupportedCohomologyGroup.{u, 0} k fV c₁ (ZMod ℓ) n).obj M ≅
      (compactlySupportedCohomologyGroup.{u, 0} k fV c₂ (ZMod ℓ) n).obj M :=
  haveI : Fintype (ZMod ℓ) := ZMod.fintype ℓ
  (etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k)) ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) n).mapIso
      ((derivedLowerShriekCompactificationIso.{u} fV c₁ c₂ (ZMod ℓ)).app
        ⟨M, isTorsionPlus_of_finite (ZMod ℓ) _ _⟩)

/-- In a distinguished triangle of the derived category, if the homology of the middle term vanishes in degrees `n₀` and `n₀+1`, the connecting map gives an isomorphism `H^{n₀}(obj₃) ≅ H^{n₀+1}(obj₁)`. -/
lemma isIso_δ_of_isZero {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)
    (h1 : IsZero ((DerivedCategory.homologyFunctor C n₀).obj T.obj₂))
    (h2 : IsZero ((DerivedCategory.homologyFunctor C n₁).obj T.obj₂)) :
    Nonempty ((DerivedCategory.homologyFunctor C n₀).obj T.obj₃ ≅
      (DerivedCategory.homologyFunctor C n₁).obj T.obj₁) := by
  have e₃ := DerivedCategory.HomologySequence.exact₃ T hT n₀ n₁ h
  have e₁ := DerivedCategory.HomologySequence.exact₁ T hT n₀ n₁ h
  have := e₃.mono_g (h1.eq_of_src _ _)
  have := e₁.epi_f (h2.eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (DerivedCategory.HomologySequence.δ T n₀ n₁ h)
  exact ⟨asIso (DerivedCategory.HomologySequence.δ T n₀ n₁ h)⟩

/-- In a distinguished triangle of the derived category, if the homology of the third term vanishes in degrees `n-1` and `n`, then `H^n(obj₁) ≅ H^n(obj₂)`. -/
lemma isIso_mor₁_of_isZero {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) (n : ℤ)
    (h1 : IsZero ((DerivedCategory.homologyFunctor C (n - 1)).obj T.obj₃))
    (h2 : IsZero ((DerivedCategory.homologyFunctor C n).obj T.obj₃)) :
    Nonempty ((DerivedCategory.homologyFunctor C n).obj T.obj₁ ≅
      (DerivedCategory.homologyFunctor C n).obj T.obj₂) := by
  have e₁ := DerivedCategory.HomologySequence.exact₁ T hT (n - 1) n (by ring)
  have := e₁.mono_g (h1.eq_of_src _ _)
  have := (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT n).2
    (h2.eq_of_tgt _ _)
  have := isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor C n).map T.mor₁)
  exact ⟨asIso ((DerivedCategory.homologyFunctor C n).map T.mor₁)⟩

/-- **Compactly supported excision** (see the module docstring). -/
theorem isZero_Hc_open_of_isZero_Hc_closed' (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
    {X U Z : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fU : U ⟶ Spec (.of k)) (fZ : Z ⟶ Spec (.of k))
    [LocallyOfFiniteType fX] [QuasiCompact fX] [IsSeparated fX]
    [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    [LocallyOfFiniteType fZ] [QuasiCompact fZ] [IsSeparated fZ]
    (jU : U ⟶ X) [IsOpenImmersion jU] (hU : jU ≫ fX = fU)
    (iZ : Z ⟶ X) [IsClosedImmersion iZ] (hZ : iZ ≫ fX = fZ)
    (hij : Set.range jU.base = (Set.range iZ.base)ᶜ)
    (jcX : CompactificationOf (Over.mk fX)) (jcU : CompactificationOf (Over.mk fU))
    (jcZ : CompactificationOf (Over.mk fZ))
    (L : EtaleModules.{u, 0} (ZMod ℓ) X) (j : ℤ)
    (hX : IsZero ((compactlySupportedCohomologyGroup.{u, 0} k fX jcX (ZMod ℓ) j).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj L)))
    (hZ' : IsZero ((compactlySupportedCohomologyGroup.{u, 0} k fZ jcZ (ZMod ℓ) (j - 1)).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ).obj L)))) :
    IsZero ((compactlySupportedCohomologyGroup.{u, 0} k fU jcU (ZMod ℓ) j).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) jU).obj L))) := by
  subst hU hZ
  haveI : Fintype (ZMod ℓ) := ZMod.fintype ℓ
  let e₁ : singlePlus _ ⋙ DerivedCategory.Plus.Q ⋙
        (etaleModuleInverseImage.{u, 0} (ZMod ℓ) jU).mapDerivedCategoryPlus ⋙
          derivedLowerShriek.{u, 0} (jU ≫ fX) (jcX.restrictOpen jU) (ZMod ℓ) ≅
      etaleModuleInverseImage.{u, 0} (ZMod ℓ) jU ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙
        derivedLowerShriek.{u, 0} (jU ≫ fX) (jcX.restrictOpen jU) (ZMod ℓ) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (singlePlusCompQIso _) _ ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle
            (etaleModuleInverseImage.{u, 0} (ZMod ℓ) jU) 0) _ ≪≫ Functor.associator _ _ _
  let e₂ : singlePlus _ ⋙ DerivedCategory.Plus.Q ⋙ derivedLowerShriek.{u, 0} fX jcX (ZMod ℓ) ≅
      DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{u, 0} fX jcX (ZMod ℓ) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (singlePlusCompQIso _) _
  let e₃ : singlePlus _ ⋙ DerivedCategory.Plus.Q ⋙
        (etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ).mapDerivedCategoryPlus ⋙
          derivedLowerShriek.{u, 0} (iZ ≫ fX) (jcX.restrictClosed iZ) (ZMod ℓ) ≅
      etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙
        derivedLowerShriek.{u, 0} (iZ ≫ fX) (jcX.restrictClosed iZ) (ZMod ℓ) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (singlePlusCompQIso _) _ ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle
            (etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ) 0) _ ≪≫ Functor.associator _ _ _
  obtain ⟨a, b, d, hT⟩ :=
    ((existsNatDistTriang_derivedLowerShriek_openClosed (ZMod ℓ) iZ jU jcX hij).whiskerLeft
      (singlePlus _)).of_iso e₁ e₂ e₃
  let G := etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))
  let : (etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).rightDerivedFunctorPlus.CommShift ℤ :=
    Functor.commShiftRightDerivedFunctorPlus _
  have : (etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).rightDerivedFunctorPlus.IsTriangulated :=
    Functor.isTriangulated_rightDerivedFunctorPlus _
  have hG := DerivedCategory.Plus.ι.map_distinguished _
    (G.map_distinguished _ (hT L))
  have hexact := DerivedCategory.HomologySequence.exact₁ _ hG (j - 1) j (by ring)
  have hZ'' := IsZero.of_iso hZ' (compactCohomologyCompactificationIso k ℓ (iZ ≫ fX)
    (jcX.restrictClosed iZ) jcZ _ (j - 1))
  have hmono := hexact.mono_g (hZ''.eq_of_src _ _)
  have h1 := @IsZero.of_mono _ _ _ _ _ _ hmono hX
  exact IsZero.of_iso h1 (compactCohomologyCompactificationIso k ℓ (jU ≫ fX) jcU
    (jcX.restrictOpen jU) _ j)

/-- **Compactly supported excision** (see the module docstring). -/
theorem nonempty_Hc_iso_openClosed (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
    {X U Z : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fU : U ⟶ Spec (.of k)) (fZ : Z ⟶ Spec (.of k))
    [LocallyOfFiniteType fX] [QuasiCompact fX] [IsSeparated fX]
    [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    [LocallyOfFiniteType fZ] [QuasiCompact fZ] [IsSeparated fZ]
    (jU : U ⟶ X) [IsOpenImmersion jU] (hU : jU ≫ fX = fU)
    (iZ : Z ⟶ X) [IsClosedImmersion iZ] (hZ : iZ ≫ fX = fZ)
    (hij : Set.range jU.base = (Set.range iZ.base)ᶜ)
    (jcX : CompactificationOf (Over.mk fX)) (jcU : CompactificationOf (Over.mk fU))
    (jcZ : CompactificationOf (Over.mk fZ))
    (L : EtaleModules.{u, 0} (ZMod ℓ) X) (j : ℤ) :
    ((IsZero ((compactlySupportedCohomologyGroup.{u, 0} k fX jcX (ZMod ℓ) (j - 1)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj L)) →
      IsZero ((compactlySupportedCohomologyGroup.{u, 0} k fX jcX (ZMod ℓ) j).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj L)) →
      Nonempty ((compactlySupportedCohomologyGroup.{u, 0} k fZ jcZ (ZMod ℓ) (j - 1)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ).obj L)) ≅
        (compactlySupportedCohomologyGroup.{u, 0} k fU jcU (ZMod ℓ) j).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) jU).obj L)))) ∧
    (IsZero ((compactlySupportedCohomologyGroup.{u, 0} k fZ jcZ (ZMod ℓ) (j - 1)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ).obj L))) →
      IsZero ((compactlySupportedCohomologyGroup.{u, 0} k fZ jcZ (ZMod ℓ) j).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ).obj L))) →
      Nonempty ((compactlySupportedCohomologyGroup.{u, 0} k fU jcU (ZMod ℓ) j).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) jU).obj L)) ≅
        (compactlySupportedCohomologyGroup.{u, 0} k fX jcX (ZMod ℓ) j).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj L)))) := by
  subst hU hZ
  haveI : Fintype (ZMod ℓ) := ZMod.fintype ℓ
  let e₁ : singlePlus _ ⋙ DerivedCategory.Plus.Q ⋙
        (etaleModuleInverseImage.{u, 0} (ZMod ℓ) jU).mapDerivedCategoryPlus ⋙
          derivedLowerShriek.{u, 0} (jU ≫ fX) (jcX.restrictOpen jU) (ZMod ℓ) ≅
      etaleModuleInverseImage.{u, 0} (ZMod ℓ) jU ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙
        derivedLowerShriek.{u, 0} (jU ≫ fX) (jcX.restrictOpen jU) (ZMod ℓ) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (singlePlusCompQIso _) _ ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle
            (etaleModuleInverseImage.{u, 0} (ZMod ℓ) jU) 0) _ ≪≫ Functor.associator _ _ _
  let e₂ : singlePlus _ ⋙ DerivedCategory.Plus.Q ⋙ derivedLowerShriek.{u, 0} fX jcX (ZMod ℓ) ≅
      DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{u, 0} fX jcX (ZMod ℓ) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (singlePlusCompQIso _) _
  let e₃ : singlePlus _ ⋙ DerivedCategory.Plus.Q ⋙
        (etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ).mapDerivedCategoryPlus ⋙
          derivedLowerShriek.{u, 0} (iZ ≫ fX) (jcX.restrictClosed iZ) (ZMod ℓ) ≅
      etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙
        derivedLowerShriek.{u, 0} (iZ ≫ fX) (jcX.restrictClosed iZ) (ZMod ℓ) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (singlePlusCompQIso _) _ ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle
            (etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ) 0) _ ≪≫ Functor.associator _ _ _
  obtain ⟨a, b, d, hT⟩ :=
    ((existsNatDistTriang_derivedLowerShriek_openClosed (ZMod ℓ) iZ jU jcX hij).whiskerLeft
      (singlePlus _)).of_iso e₁ e₂ e₃
  let G := etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))
  let : (etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).rightDerivedFunctorPlus.CommShift ℤ :=
    Functor.commShiftRightDerivedFunctorPlus _
  have : (etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).rightDerivedFunctorPlus.IsTriangulated :=
    Functor.isTriangulated_rightDerivedFunctorPlus _
  have hG := DerivedCategory.Plus.ι.map_distinguished _
    (G.map_distinguished _ (hT L))
  have hZ'' := fun n => compactCohomologyCompactificationIso k ℓ (iZ ≫ fX)
    (jcX.restrictClosed iZ) jcZ
    ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ).obj L)) n
  have hU'' := fun n => compactCohomologyCompactificationIso k ℓ (jU ≫ fX) jcU
    (jcX.restrictOpen jU) ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) jU).obj L)) n
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · obtain ⟨e⟩ := isIso_δ_of_isZero _ hG (j - 1) j (by ring) h1 h2
    exact ⟨(hZ'' (j - 1)).symm ≪≫ e ≪≫ (hU'' j).symm⟩
  · have z1 := IsZero.of_iso h1 (hZ'' (j - 1))
    have z2 := IsZero.of_iso h2 (hZ'' j)
    obtain ⟨e⟩ := isIso_mor₁_of_isZero _ hG j z1 z2
    exact ⟨hU'' j ≪≫ e⟩

end ChowlaDraft
