module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedSite
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtalePointUniverse
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkTensorComparison
public import StacksFrontier.CategoryTheory.Sites.Point.ConstantSheafFiber

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Every module over the constant ringed site with field coefficients is flat

For the constant ringed site `(𝒞, Λ̲)` with `Λ` a field, every sheaf of modules is flat
(`AlgebraicGeometry.SheafOfModules.IsFlat`): by the stalk criterion (Stacks 05VC) it suffices to
see that stalks at a conservative family of points are flat over the stalk of `Λ̲`, which is
the field `Λ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v₁ v₂ u₁ u₂

namespace ChowlaDraft
namespace PR2

section Transport

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (e : C ≌ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [e.inverse.IsDenseSubsite K J]

/-- The image of a conservative family of points of `(C, J)` under an equivalence of sites is a
conservative family of points of `(D, K)`. -/
theorem isConservativeFamilyOfPoints_map_equivalence [LocallySmall.{w} D] [HasSheafify J (Type w)]
    [HasSheafify K (Type w)] {t : Type*} (p : t → J.Point.{w})
    (hp : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints) :
    (ObjectProperty.ofObj (fun i => (p i).map e.functor K)).IsConservativeFamilyOfPoints := by
  refine ⟨⟨fun {G H} f hf => ?_⟩⟩
  haveI : (e.functor.sheafPushforwardContinuous (Type w) J K).IsEquivalence :=
    inferInstanceAs ((Equivalence.sheafCongr J K e (Type w)).symm.functor.IsEquivalence)
  haveI : ∀ Φ : (ObjectProperty.ofObj p).FullSubcategory,
      IsIso (Φ.obj.sheafFiber.map ((e.functor.sheafPushforwardContinuous (Type w) J K).map f)) :=
    fun Φ => by
      obtain ⟨Φ, hΦ⟩ := Φ
      obtain ⟨i⟩ := hΦ
      have := hf ⟨(p i).map e.functor K, ⟨i⟩⟩
      exact (NatIso.isIso_map_iff ((p i).sheafFiberMapIso e.functor K (Type w)) f).1 this
  haveI : IsIso ((e.functor.sheafPushforwardContinuous (Type w) J K).map f) :=
    hp.jointlyReflectIsomorphisms_type.isIso _
  exact isIso_of_reflects_iso f (e.functor.sheafPushforwardContinuous (Type w) J K)

end Transport

section Field

variable {C : Type u₁} [Category.{v₁} C] [LocallySmall.{w} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  [HasWeakSheafify J CommRingCat.{w}]

/-- **Every module over the constant ringed site with field coefficients is flat.** -/
theorem isFlat_constantSheaf_of_field (Λ : Type w) [Field Λ] {t : Type*} (p : t → J.Point.{w})
    (hp : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints)
    (F : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf
      ((constantSheaf J CommRingCat.{w}).obj (CommRingCat.of Λ)))) :
    AlgebraicGeometry.SheafOfModules.IsFlat F := by
  refine Stacks.isFlat_of_forall_isFlatModuleStalk _ F p hp (fun i => ?_)
  let eS : ((p i).presheafFiber (A := CommRingCat.{w}).obj
      ((constantSheaf J CommRingCat.{w}).obj (CommRingCat.of Λ)).obj : Type w) ≃+* Λ :=
    ((Sites.constantSheafFiberNatIso (p i)).app (CommRingCat.of Λ)).commRingCatIsoToRingEquiv
  have hS := eS.toMulEquiv.isField (Field.toIsField Λ)
  letI : Field _ := hS.toField
  show Module.Flat _ _
  infer_instance

end Field

section Etale

open Stacks.EtaleCohomology AlgebraicGeometry

universe u

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- **Every sheaf of modules over the constant ringed étale site `(Y_ét, ℤ/ℓ)` is flat.** -/
theorem isFlat_etaleRingedSite (Y : Scheme.{u})
    (M : SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (etaleRingedSite.{u, 0} (ZMod ℓ) Y).O)) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u + 1, u + 1, u + 1, u + 1}
      (O := (etaleRingedSite.{u, 0} (ZMod ℓ) Y).O) M := by
  haveI : GrothendieckTopology.HasEnoughPoints.{u + 1} Y.smallEtaleTopology :=
    Scheme.hasEnoughPoints_smallEtaleTopology.{0, u} Y
  obtain ⟨P, -, hP⟩ := GrothendieckTopology.HasEnoughPoints.exists_objectProperty
    Y.smallEtaleTopology
  have hP' : (ObjectProperty.ofObj (Subtype.val : Subtype P → _)).IsConservativeFamilyOfPoints := by
    rwa [ObjectProperty.ofObj_subtypeVal]
  have hP'' := isConservativeFamilyOfPoints_map_equivalence.{u + 1}
    (AsSmall.equiv : Y.Etale ≌ AsSmall.{u + 1} Y.Etale) Y.smallEtaleTopology
    (etaleSmallModelTopology.{u, 0} Y) _ hP'
  exact isFlat_constantSheaf_of_field _ (ULift.{u + 1} (ZMod ℓ)) _ hP'' M

end Etale

end PR2
end ChowlaDraft
