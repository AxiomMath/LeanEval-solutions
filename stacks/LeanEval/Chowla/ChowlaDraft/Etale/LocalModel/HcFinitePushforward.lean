module

public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafTransport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperCohomologyExtComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompactSupportLeray
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.IntegralCohomologicalDimension

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# `H^i_c` along a finite morphism

For a finite morphism `π : Y ⟶ U` of schemes over `Spec k` and `M` an étale `ZMod ℓ`-module on
`Y`, `H^i_c(Y, M) ≅ H^i_c(U, π_* M)` (Leray for `Y → U → Spec k`, with `Y` its own
compactification over `U`, `Rπ_! = π_*` exact).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits

universe u

namespace ChowlaDraft

attribute [local instance] HasDerivedCategory.standard

/-- `Rπ_! (M[0]) ≅ (π_* M)[0]` for `π` finite, computed through the compactification `Y`. -/
noncomputable def derivedLowerShriekSingleIsoOfIsFinite {Y U : Scheme.{u}} (π : Y ⟶ U) [IsFinite π]
    [Etale π] (Λ : Type) [Ring Λ] (M : EtaleModules.{u, 0} Λ Y) :
    (derivedLowerShriek.{u, 0} π (CompactificationOf.ofProper π) Λ).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj ((etaleModuleDirectImage.{u, 0} Λ π).obj M) := by
  haveI : IsIntegralHom π := inferInstance
  haveI hL : PreservesFiniteLimits (etaleModuleDirectImage.{u, 0} Λ π) :=
    ((exactFunctor_iff _).mp (etaleModuleDirectImage_exact_of_isIntegralHom Λ π)).1
  haveI hC : PreservesFiniteColimits (etaleModuleDirectImage.{u, 0} Λ π) :=
    ((exactFunctor_iff _).mp (etaleModuleDirectImage_exact_of_isIntegralHom Λ π)).2
  haveI : (etaleModuleExtensionByZero.{u, 0} Λ (𝟙 Y)).Additive := inferInstance
  have e1 := ((singleFunctorCompRightDerivedFunctorPlusIso
    (etaleModuleExtensionByZero.{u, 0} Λ (𝟙 Y))).app M)
  have e2 := ((singleFunctorCompRightDerivedFunctorPlusIso
    (etaleModuleDirectImage.{u, 0} Λ π)).app M)
  exact (etaleModuleDerivedDirectImage.{u, 0} Λ π).mapIso
      (e1 ≪≫ (DerivedCategory.Plus.singleFunctor _ 0).mapIso
        ((etaleModuleExtensionByZeroIdIso Λ Y).app M)) ≪≫ e2

/-- **`H^i_c` along a finite morphism**: for `π : Y ⟶ U` finite étale and `f : U ⟶ Spec k`,
`H^i_c(Y, M) ≅ H^i_c(U, π_* M)` for an étale `ZMod ℓ`-module `M` on `Y` (computed through arbitrary
compactifications). -/
theorem nonempty_Hc_directImage_equiv {k : Type u} [Field k] {Y U : Scheme.{u}} (π : Y ⟶ U)
    [IsFinite π] [Etale π] (f : U ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated f] [CompactSpace U] [QuasiSeparatedSpace U] [CompactSpace Y]
    [QuasiSeparatedSpace Y] [LocallyOfFiniteType (π ≫ f)] [QuasiCompact (π ≫ f)]
    [IsSeparated (π ≫ f)] (j : CompactificationOf (Over.mk f))
    (jY : CompactificationOf (Over.mk (π ≫ f))) (ℓ : ℕ) [Fact ℓ.Prime]
    (M : EtaleModules.{u, 0} (ZMod ℓ) Y) (i : ℤ) :
    Nonempty ((compactlySupportedCohomologyGroup.{u, 0} k (π ≫ f) jY (ZMod ℓ) i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj M) ≃ₗ[ZMod ℓ]
      (compactlySupportedCohomologyGroup.{u, 0} k f j (ZMod ℓ) i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) π).obj M))) := by
  have hK : isTorsionPlus.{u, 0} (ZMod ℓ) Y ((DerivedCategory.Plus.singleFunctor _ 0).obj M) :=
    fun _ => isTorsionEtaleModule_of_natCast_eq_zero (ZMod ℓ) ℓ (Fact.out : ℓ.Prime).pos
      (ZMod.natCast_self ℓ) _
  let L := (compactlySupportedCohomologyGroupLerayIso k π f (CompactificationOf.ofProper π) j jY
    (ZMod ℓ) i).app ⟨_, hK⟩
  exact ⟨(L ≪≫ ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) i).mapIso
    ((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).mapIso
      ((derivedLowerShriek.{u, 0} f j (ZMod ℓ)).mapIso
        (derivedLowerShriekSingleIsoOfIsFinite π (ZMod ℓ) M))))).toLinearEquiv⟩

end ChowlaDraft
