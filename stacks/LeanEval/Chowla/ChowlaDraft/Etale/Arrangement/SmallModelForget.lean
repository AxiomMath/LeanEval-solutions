module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.InitOpenKunnethGeometry
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Step1Concrete
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.KunnethVanishing

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The underlying abelian sheaf of `ι^* Φ M`

For `Φ = etaleModulesEquivalence` and `ι = smallModelHom`, `ι^* Φ M` has the same underlying abelian
sheaf as `M`: `ι^* ≅ ψ_*` (`ψ = smallModelHomInv`) is precomposition with the comparison.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.EtaleCohomology.Purity Stacks.EtaleCohomology.EtaleCoefficients

namespace ChowlaDraft

variable (Λ : Type) [CommRing Λ] (X : Scheme.{u})

local instance (priority := high) hasWeakSheafify_topology_commRingCat :
    HasWeakSheafify (topology X) CommRingCat.{u + 1} :=
  sheafToPresheaf_isRightAdjoint _ _

local instance (priority := high) hasWeakSheafify_etaleSmallModelTopology_commRingCat :
    HasWeakSheafify (etaleSmallModelTopology.{u, 0} X) CommRingCat.{u + 1} :=
  sheafToPresheaf_isRightAdjoint _ _

/-- The pushforward of module sheaves along `smallModelHom` is an equivalence. -/
noncomputable def smallModelPushforwardEquivalence :
    SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf
      (ringedTopos (ULift.{u + 1} Λ) X).O) ≌
    SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf (smallModelTopos Λ X).O) :=
  RingedToposSiteHom.pushforwardToposEquivalence.{u + 1} (φ := smallModelHom Λ X)
      (ψ := smallModelHomInv Λ X) (isConstantFSharp_smallModelHom Λ X)
      (isConstantFSharp_smallModelHomInv Λ X) (smallModelComparisonCounitIso X)
      (smallModelComparisonUnitIso X)

/-- The pullback along `smallModelHom` is the pushforward along its inverse. -/
noncomputable def smallModelHomPullbackIsoPushforwardInv :
    (smallModelHom Λ X).pullbackTopos ≅ (smallModelHomInv Λ X).pushforwardTopos :=
  Adjunction.leftAdjointUniq (smallModelHom Λ X).pullbackPushforwardAdjunctionTopos
    (smallModelPushforwardEquivalence Λ X).symm.toAdjunction

open Opposite in
/-- Abelian sheaves: the round trip through the small model `AsSmall` and the small model `Site`
is isomorphic to the identity. -/
noncomputable def smallModelRoundTripIso (S : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (EtaleCoefficients.sheafEquiv X AddCommGrpCat.{u + 1}).inverse.obj
      (((smallModelComparisonInv X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (topology X) (etaleSmallModelTopology.{u, 0} X)).obj
        (((AsSmall.equiv : X.Etale ≌ AsSmall.{u + 1} X.Etale).sheafCongr X.smallEtaleTopology
          (etaleSmallModelTopology.{u, 0} X) AddCommGrpCat.{u + 1}).functor.obj S)) ≅ S := by
  refine (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun U => ?_) ?_)
  · exact S.obj.mapIso ((EtaleCoefficients.equiv X).unitIso.app (unop U)).op
  · intro U V g
    have := (EtaleCoefficients.equiv X).unitIso.hom.naturality g.unop
    change S.obj.map _ ≫ S.obj.map _ = S.obj.map _ ≫ S.obj.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun k => S.obj.map k.op) this.symm

/-- The underlying abelian sheaf of the module sheaf attached to a sheaf of `ULift Λ`-modules is
the sheaf of underlying abelian groups. -/
noncomputable def toSheafEtaleRingedModulesIso
    (G : Sheaf (etaleSmallModelTopology.{u, 0} X) (ModuleCat.{u + 1} (ULift.{u + 1} Λ))) :
    (SheafOfModules.toSheaf (Stacks.SheafOfModules.Tensor.ringSheaf
        (etaleRingedSite.{u, 0} Λ X).O)).obj
      ((etaleRingedModulesEquivalence.{u, 0} Λ X).functor.obj G) ≅
    (sheafCompose (etaleSmallModelTopology.{u, 0} X)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} Λ)) AddCommGrpCat.{u + 1})).obj G :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (Iso.refl _) ≪≫
    (sheafCompose (etaleSmallModelTopology.{u, 0} X)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} Λ)) AddCommGrpCat.{u + 1})).mapIso
      ((Stacks.ConstantRingModules.moduleSheafEquivalence.{u + 1} (ULift.{u + 1} Λ)
        (etaleSmallModelTopology.{u, 0} X)
        (Stacks.ConstantRingModules.constantRingedSiteRingMap (etaleSmallModelTopology.{u, 0} X)
          (ULift.{u + 1} Λ))).counitIso.app G)

/-- The underlying abelian sheaf of `Φ M` on the small model `AsSmall`. -/
noncomputable def toSheafEtaleModulesEquivalenceIso (M : EtaleModules.{u, 0} Λ X) :
    (SheafOfModules.toSheaf (Stacks.SheafOfModules.Tensor.ringSheaf
        (etaleRingedSite.{u, 0} Λ X).O)).obj
      ((etaleModulesEquivalence.{u, 0} Λ X).functor.obj M) ≅
    ((AsSmall.equiv : X.Etale ≌ AsSmall.{u + 1} X.Etale).sheafCongr X.smallEtaleTopology
      (etaleSmallModelTopology.{u, 0} X) AddCommGrpCat.{u + 1}).functor.obj
      ((etaleModuleForgetAb.{u, 0} Λ X).obj M) :=
  toSheafEtaleRingedModulesIso Λ X _ ≪≫
    (fullyFaithfulSheafToPresheaf _ _).preimageIso (Iso.refl _)

/-- **The underlying abelian sheaf of `ι^* Φ M` is the underlying abelian sheaf of `M`.** -/
noncomputable def etaleToSheafSmallModelHomPullbackIso (M : EtaleModules.{u, 0} Λ X) :
    (etaleToSheaf (ULift.{u + 1} Λ) X).obj
      ((smallModelHom Λ X).pullbackTopos.obj
        ((etaleModulesEquivalence.{u, 0} Λ X).functor.obj M)) ≅
      (etaleModuleForgetAb.{u, 0} Λ X).obj M :=
  (ProjectionFormulaConstant.siteSheafEquiv X).functor.mapIso
    ((SheafOfModules.toSheaf _).mapIso
      ((smallModelHomPullbackIsoPushforwardInv Λ X).app _)) ≪≫
  (ProjectionFormulaConstant.siteSheafEquiv X).functor.mapIso
    (((smallModelComparisonInv X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (topology X) (etaleSmallModelTopology.{u, 0} X)).mapIso
      (toSheafEtaleModulesEquivalenceIso Λ X M)) ≪≫
  smallModelRoundTripIso X _

end ChowlaDraft
