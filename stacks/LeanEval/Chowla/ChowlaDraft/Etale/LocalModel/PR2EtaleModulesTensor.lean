module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.PR2TensorCompat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# `etaleModulesEquivalence` intertwines `- ⊗ N` with `- ⊗_R ΦN`

Assembles `nonempty_etaleModulesEquivalence_tensorRightIso` from the three compatibilities of
`PR2TensorCompat` along the decomposition
`etaleModulesEquivalence = sheafCongr ⋙ restrictScalars ⋙ (moduleSheafEquivalence).inverse`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  MonoidalCategory

universe u

namespace ChowlaDraft
namespace PR2

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules

/-- **Monoidal compatibility of `etaleModulesEquivalence` (abelian level).** The equivalence
`Sh(Y_ét, ℤ/ℓ) ≌ Mod(Y_ét, Λ̲)` carries `- ⊗ N` to `- ⊗_R N` (`flatTwist`), naturally. -/
theorem nonempty_etaleModulesEquivalence_tensorRightIso {ℓ : ℕ} [Fact ℓ.Prime] {Y : Scheme.{u}}
    (N : EtaleModules.{u, 0} (ZMod ℓ) Y) :
    Nonempty (MonoidalCategory.tensorRight N ⋙
        (etaleModulesEquivalence.{u, 0} (ZMod ℓ) Y).functor ≅
      (etaleModulesEquivalence.{u, 0} (ZMod ℓ) Y).functor ⋙
        Stacks.DerivedTensor.RingedSite.flatTwist (etaleRingedSite.{u, 0} (ZMod ℓ) Y).O
          ((etaleModulesEquivalence.{u, 0} (ZMod ℓ) Y).functor.obj N)) := by
  -- `Φ = sheafCongr ⋙ restrict-scalars (ULift Λ ≃ Λ) ⋙ (moduleSheafEquivalence).inverse`
  haveI : ∀ X : AsSmall.{u + 1} Y.Etale, PreservesColimitsOfShape
      ((etaleSmallModelTopology.{u, 0} Y).Cover X)ᵒᵖ (forget (ModuleCat.{u + 1} (ZMod ℓ))) :=
    fun X => (etaleModules_preservesFilteredColimits_forget.{u} (ZMod ℓ)).preserves_filtered_colimits _
  haveI : HasWeakSheafify (etaleSmallModelTopology.{u, 0} Y) (ModuleCat.{u + 1} (ZMod ℓ)) :=
    sheafToPresheaf_isRightAdjoint _ _
  haveI : ((etaleSmallModelTopology.{u, 0} Y).W (A := ModuleCat.{u + 1} (ZMod ℓ))).IsMonoidal :=
    isMonoidal_W_of_equivalence (AsSmall.equiv : Y.Etale ≌ AsSmall.{u + 1} Y.Etale)
      Y.smallEtaleTopology _ _
  have h₁ := nonempty_sheafCongr_tensorRight_iso.{u + 1, 0, _, _, _, _}
    (AsSmall.equiv : Y.Etale ≌ AsSmall.{u + 1} Y.Etale) Y.smallEtaleTopology
    (etaleSmallModelTopology.{u, 0} Y) (Λ := ZMod ℓ) N
  haveI : ∀ X : AsSmall.{u + 1} Y.Etale, PreservesColimitsOfShape
      ((etaleSmallModelTopology.{u, 0} Y).Cover X)ᵒᵖ
      (forget (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod ℓ)))) := fun X =>
    (comp_preservesFilteredColimits (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod ℓ)))
      AddCommGrpCat.{u + 1}) (forget AddCommGrpCat.{u + 1}) :
      PreservesFilteredColimitsOfSize.{u + 1, u + 1}
        (forget (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod ℓ))))).preserves_filtered_colimits _
  haveI : HasWeakSheafify (etaleSmallModelTopology.{u, 0} Y)
      (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod ℓ))) :=
    sheafToPresheaf_isRightAdjoint _ _
  haveI : ((etaleSmallModelTopology.{u, 0} Y).W
      (A := ModuleCat.{u + 1} (ULift.{u + 1} (ZMod ℓ)))).IsMonoidal :=
    isMonoidal_W_of_ringEquiv.{u + 1, 0, _, _} (etaleSmallModelTopology.{u, 0} Y)
      (ULift.ringEquiv : ULift.{u + 1} (ZMod ℓ) ≃+* ZMod ℓ)
  have h₂ := nonempty_sheafCompose_restrictScalars_tensorRight_iso.{u + 1, 0, _, _}
    (etaleSmallModelTopology.{u, 0} Y) (ULift.ringEquiv : ULift.{u + 1} (ZMod ℓ) ≃+* ZMod ℓ)
    (((AsSmall.equiv : Y.Etale ≌ AsSmall.{u + 1} Y.Etale).sheafCongr Y.smallEtaleTopology
      (etaleSmallModelTopology.{u, 0} Y) (ModuleCat.{u + 1} (ZMod ℓ))).functor.obj N)
  have h₃ := nonempty_moduleSheafEquivalence_inverse_tensorRight_iso.{u + 1, _, _}
    (etaleSmallModelTopology.{u, 0} Y) (etaleRingedSite.{u, 0} (ZMod ℓ) Y).O
    (Stacks.ConstantRingModules.constantRingedSiteRingMap (etaleSmallModelTopology.{u, 0} Y)
      (ULift.{u + 1} (ZMod ℓ)))
    ((sheafCompose (etaleSmallModelTopology.{u, 0} Y)
      (ModuleCat.restrictScalars.{u + 1} (ULift.ringEquiv : ULift.{u + 1} (ZMod ℓ) ≃+* ZMod ℓ).toRingHom)).obj
      (((AsSmall.equiv : Y.Etale ≌ AsSmall.{u + 1} Y.Etale).sheafCongr Y.smallEtaleTopology
      (etaleSmallModelTopology.{u, 0} Y) (ModuleCat.{u + 1} (ZMod ℓ))).functor.obj N))
  exact nonempty_comp_iso h₁ (nonempty_comp_iso h₂ h₃)

end PR2
end ChowlaDraft
