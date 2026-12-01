module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.QuasiSeparatedAux
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.PR2RestrictScalarsMonoidal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedSite
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleFlatTensorExact
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.FlatRightFactorDerived

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# `etaleModulesEquivalence` is compatible with `- ⊗ N`

Three general compatibilities of the functors making up
`Stacks.EtaleCohomology.etaleModulesEquivalence` with the tensor product (right tensoring with a
fixed sheaf `N`):

* `nonempty_sheafCongr_tensorRight_iso`: transport along an equivalence of sites;
* `nonempty_sheafCompose_restrictScalars_tensorRight_iso`: restriction of scalars along a ring
  isomorphism;
* `nonempty_moduleSheafEquivalence_inverse_tensorRight_iso`: the equivalence
  `Sheaf J (ModuleCat Λ) ≌ SheafOfModules R` for a sheafification `R` of the constant ring `Λ`
  carries the sheafified tensor product to the tensor product over `R` (Stacks 0GMW).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory


universe w r s u₁ v₁ u₂ v₂

namespace ChowlaDraft
namespace PR2

/-- Intertwinings compose. -/
theorem nonempty_comp_iso {A B D : Type*} [Category* A] [Category* B] [Category* D]
    {T : A ⥤ A} {T' : B ⥤ B} {T'' : D ⥤ D} {F : A ⥤ B} {G : B ⥤ D}
    (h₁ : Nonempty (T ⋙ F ≅ F ⋙ T')) (h₂ : Nonempty (T' ⋙ G ≅ G ⋙ T'')) :
    Nonempty (T ⋙ (F ⋙ G) ≅ (F ⋙ G) ⋙ T'') := by
  obtain ⟨i₁⟩ := h₁
  obtain ⟨i₂⟩ := h₂
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i₁ G ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F i₂ ≪≫ (Functor.associator _ _ _).symm⟩

section SheafCongr

/-- The class `W` of sheafification is monoidal on a site equivalent to a site where it is. -/
theorem isMonoidal_W_of_equivalence {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (e : C ≌ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [e.inverse.IsDenseSubsite K J] (A : Type*) [Category* A] [MonoidalCategory A]
    [(J.W (A := A)).IsMonoidal] : (K.W (A := A)).IsMonoidal :=
  haveI : (e.functor.sheafPushforwardContinuous A J K).EssSurj :=
    inferInstanceAs ((e.sheafCongr J K A).inverse.EssSurj)
  GrothendieckTopology.W.transport_isMonoidal K A J e.functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (e : C ≌ D)
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) [e.inverse.IsDenseSubsite K J]
  {Λ : Type r} [CommRing Λ]
  [HasWeakSheafify J (ModuleCat.{max w r} Λ)] [HasWeakSheafify K (ModuleCat.{max w r} Λ)]
  [(J.W (A := ModuleCat.{max w r} Λ)).IsMonoidal] [(K.W (A := ModuleCat.{max w r} Λ)).IsMonoidal]

attribute [local instance] Sheaf.monoidalCategory in
/-- **Transport along an equivalence of sites is compatible with `- ⊗ N`.** -/
theorem nonempty_sheafCongr_tensorRight_iso (N : Sheaf J (ModuleCat.{max w r} Λ)) :
    Nonempty (tensorRight N ⋙ (e.sheafCongr J K (ModuleCat.{max w r} Λ)).functor ≅
      (e.sheafCongr J K (ModuleCat.{max w r} Λ)).functor ⋙
        tensorRight ((e.sheafCongr J K (ModuleCat.{max w r} Λ)).functor.obj N)) := by
  let A := ModuleCat.{max w r} Λ
  let P : (Cᵒᵖ ⥤ A) ⥤ (Dᵒᵖ ⥤ A) := (Functor.whiskeringLeft _ _ A).obj e.inverse.op
  letI : MonoidalCategory (Sheaf K A) := Sheaf.monoidalCategory K A
  letI : P.Monoidal := inferInstance
  let G : (Cᵒᵖ ⥤ A) ⥤ Sheaf K A := P ⋙ presheafToSheaf K A
  let adj : (P ⋙ presheafToSheaf K A ⋙ (e.sheafCongr J K A).inverse) ⊣ sheafToPresheaf J A :=
    ((e.op.congrLeft.toAdjunction.comp (sheafificationAdjunction K A)).comp
      (e.sheafCongr J K A).symm.toAdjunction).ofNatIsoRight
      (Equivalence.transportIsoSheafToPresheaf J K e A)
  let i₁ : presheafToSheaf J A ≅ P ⋙ presheafToSheaf K A ⋙ (e.sheafCongr J K A).inverse :=
    (sheafificationAdjunction J A).leftAdjointUniq adj
  let i₂ : presheafToSheaf J A ⋙ (e.sheafCongr J K A).functor ≅ G :=
    Functor.isoWhiskerRight i₁ _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft P (Functor.associator _ _ _) ≪≫
      Functor.isoWhiskerLeft P (Functor.isoWhiskerLeft _ (e.sheafCongr J K A).counitIso) ≪≫
      Functor.isoWhiskerLeft P (Functor.rightUnitor _)
  haveI : Localization.Lifting (presheafToSheaf J A) J.W G (e.sheafCongr J K A).functor := ⟨i₂⟩
  letI : (e.sheafCongr J K A).functor.Monoidal :=
    Localization.Monoidal.functorMonoidalOfComp (presheafToSheaf J A) J.W
      (e.sheafCongr J K A).functor G
  exact ⟨NatIso.ofComponents
    (fun X => (Functor.Monoidal.μIso (e.sheafCongr J K A).functor X N).symm)
    (fun f => by
      simp only [Functor.comp_map, Functor.Monoidal.μIso_inv, Iso.symm_hom]
      exact (Functor.OplaxMonoidal.δ_natural_left _ f N).symm)⟩

end SheafCongr

section RestrictScalars

/-- The class `W` of sheafification of module presheaves is monoidal over `R` as soon as it is over
a ring `S` isomorphic to `R`. -/
theorem isMonoidal_W_of_ringEquiv {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
    {R : Type (max w s)} {S : Type s} [CommRing R] [CommRing S] (e : R ≃+* S)
    [HasWeakSheafify J (ModuleCat.{max w s} R)] [HasWeakSheafify J (ModuleCat.{max w s} S)]
    [(J.W (A := ModuleCat.{max w s} S)).IsMonoidal] :
    (J.W (A := ModuleCat.{max w s} R)).IsMonoidal := by
  letI : (ModuleCat.restrictScalars.{max w s} e.toRingHom).Monoidal :=
    PR2.restrictFunMonoidal.{w, s} e
  let E : ModuleCat.{max w s} S ≌ ModuleCat.{max w s} R :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  letI : E.functor.Monoidal := PR2.restrictFunMonoidal.{w, s} e
  letI : (ModuleCat.restrictScalars.{max w s} e.symm.toRingHom).Monoidal :=
    E.inverseMonoidal
  have h1 : J.HasSheafCompose (ModuleCat.restrictScalars.{max w s} e.symm.toRingHom) :=
    PR2.hasSheafCompose_restrictScalars_symm.{w, s} J e
  have h2 : J.PreservesSheafification (ModuleCat.restrictScalars.{max w s} e.symm.toRingHom) :=
    inferInstance
  have h3 : (ModuleCat.restrictScalars.{max w s} e.symm.toRingHom).Full := inferInstance
  have h4 : (ModuleCat.restrictScalars.{max w s} e.symm.toRingHom).Faithful := inferInstance
  have h5 : (J.W (A := ModuleCat.{max w s} R)).IsMultiplicative := inferInstance
  exact isMonoidal_W_of_monoidal_fullyFaithful J (ModuleCat.restrictScalars.{max w s} e.symm.toRingHom)

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {R : Type (max w s)} {S : Type s} [CommRing R] [CommRing S] (e : R ≃+* S)
  [HasWeakSheafify J (ModuleCat.{max w s} R)] [HasWeakSheafify J (ModuleCat.{max w s} S)]
  [(J.W (A := ModuleCat.{max w s} R)).IsMonoidal] [(J.W (A := ModuleCat.{max w s} S)).IsMonoidal]
  [J.HasSheafCompose (ModuleCat.restrictScalars.{max w s} e.toRingHom)]

attribute [local instance] Sheaf.monoidalCategory in
/-- **Restriction of scalars along a ring isomorphism is compatible with `- ⊗ N`.** -/
theorem nonempty_sheafCompose_restrictScalars_tensorRight_iso (N : Sheaf J (ModuleCat.{max w s} S)) :
    Nonempty (tensorRight N ⋙ sheafCompose J (ModuleCat.restrictScalars.{max w s} e.toRingHom) ≅
      sheafCompose J (ModuleCat.restrictScalars.{max w s} e.toRingHom) ⋙
        tensorRight ((sheafCompose J (ModuleCat.restrictScalars.{max w s} e.toRingHom)).obj N)) := by
  letI : (ModuleCat.restrictScalars.{max w s} e.toRingHom).Monoidal :=
    PR2.restrictFunMonoidal.{w, s} e
  exact nonempty_sheafCompose_tensorRight_iso J (ModuleCat.restrictScalars.{max w s} e.toRingHom) N

end RestrictScalars

section ModuleSheafTensorAux
open CategoryTheory.Sheaf

section Prod
/-- Evaluation of `(F × F) ⋙ uncurry T` on a morphism of the form `(f, 𝟙 y)`: it is the component `(T.map (F.map f)).app (F.obj y)`. -/
lemma uncurry_prod_map_id {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (F : A ⥤ B) (T : B ⥤ B ⥤ D) {x x' : A} (f : x ⟶ x') (y : A) :
    ((F.prod F) ⋙ Functor.uncurry.obj T).map (X := (x, y)) (Y := (x', y)) (f, 𝟙 y) =
      (T.map (F.map f)).app (F.obj y) := by
  simp [Functor.uncurry]
end Prod

section Base
variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {Λ : Type w} [CommRing Λ] (O : Sheaf J CommRingCat.{w})
  (a : (Functor.const Cᵒᵖ).obj (CommRingCat.of Λ) ⟶ O.obj)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
/-- The map `constRing Λ ⟶ O` induced by `a`. -/
noncomputable abbrev constMap : Stacks.PresheafOfModules.constRing (C := C) Λ ⟶ (Stacks.SheafOfModules.Tensor.ringSheaf O).obj :=
  toRingCatMap J a

end Base

section ModuleSheafTensor

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {Λ : Type w} [CommRing Λ] (O : Sheaf J CommRingCat.{w})
  (a : (Functor.const Cᵒᵖ).obj (CommRingCat.of Λ) ⟶ O.obj)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Presheaf.IsLocallyInjective J (constMap J O a)] [Presheaf.IsLocallySurjective J (constMap J O a)]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.HasSheafCompose (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
  [HasWeakSheafify J (ModuleCat.{w} Λ)]

instance : Presheaf.IsLocallyInjective J (toRingCatMap J a) :=
  inferInstanceAs (Presheaf.IsLocallyInjective J (constMap J O a))

instance : Presheaf.IsLocallySurjective J (toRingCatMap J a) :=
  inferInstanceAs (Presheaf.IsLocallySurjective J (constMap J O a))

/-- The sheafification functor from `Λ`-module presheaves to module sheaves over `O`. -/
noncomputable def moduleSheafS : (Cᵒᵖ ⥤ ModuleCat.{w} Λ) ⥤ SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O) :=
  Stacks.PresheafOfModules.ofFunctor.{w} Λ ⋙ PresheafOfModules.sheafification (constMap J O a)

/-- `S ≅ L ⋙ E.inverse`. -/
noncomputable def moduleSheafSIso :
    presheafToSheaf J (ModuleCat.{w} Λ) ⋙
      (Stacks.ConstantRingModules.moduleSheafEquivalence.{w} Λ J (R := Stacks.SheafOfModules.Tensor.ringSheaf O) (constMap J O a)).inverse ≅
    moduleSheafS J O a := by
  let E := Stacks.ConstantRingModules.moduleSheafEquivalence.{w} Λ J (R := Stacks.SheafOfModules.Tensor.ringSheaf O) (constMap J O a)
  have adjA : presheafToSheaf J (ModuleCat.{w} Λ) ⋙ E.inverse ⊣
      E.functor ⋙ sheafToPresheaf J (ModuleCat.{w} Λ) :=
    (sheafificationAdjunction J _).comp E.symm.toAdjunction
  have adjB : moduleSheafS J O a ⊣ E.functor ⋙ sheafToPresheaf J (ModuleCat.{w} Λ) :=
    (((Stacks.ConstantRingModules.presheafEquivalence.{w} (C := C) Λ).symm.toAdjunction).comp
      (PresheafOfModules.sheafificationAdjunction (constMap J O a))).ofNatIsoRight
      (Stacks.ConstantRingModules.toModuleSheafCompSheafToPresheafIso.{w} Λ J _).symm
  exact adjA.leftAdjointUniq adjB


open Stacks.PresheafOfModules in
/-- Pointwise tensor product of `Λ`-module presheaves, as presheaves of modules. -/
noncomputable def tensorObjOfFunctorIso (X Y : Cᵒᵖ ⥤ ModuleCat.{w} Λ) :
    PresheafOfModules.tensorObj (O := (Functor.const Cᵒᵖ).obj (CommRingCat.of Λ))
      ((ofFunctor.{w} Λ).obj X) ((ofFunctor.{w} Λ).obj Y) ≅ (ofFunctor.{w} Λ).obj (X ⊗ Y) :=
  PresheafOfModules.isoMk (fun U => Iso.refl _) (by
    intro U V f
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    rfl)


section Lhs
attribute [local instance] Sheaf.monoidalCategory

variable [(J.W (A := ModuleCat.{w} Λ)).IsMonoidal]

/-- `M ⊗ N ≅ L (M.obj ⊗ N.obj)` naturally in the sheaf `M`. -/
noncomputable def tensorRightSheafIso (N : Sheaf J (ModuleCat.{w} Λ)) :
    tensorRight N ≅ sheafToPresheaf J (ModuleCat.{w} Λ) ⋙ tensorRight N.obj ⋙
      presheafToSheaf J (ModuleCat.{w} Λ) :=
  NatIso.ofComponents
    (fun M =>
      ((asIso ((sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app M)).symm ⊗ᵢ
        (asIso ((sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app N)).symm) ≪≫
      Functor.Monoidal.μIso (presheafToSheaf J (ModuleCat.{w} Λ)) (sheafToPresheaf J _ |>.obj M) N.obj)
    (fun {M M'} f => by
      simp only [Functor.comp_obj, Functor.id_obj, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
        asIso_inv, Functor.comp_map, Functor.Monoidal.μIso_hom, Category.assoc]
      change f ▷ N ≫ _ = _ ≫ _ ≫ (presheafToSheaf J (ModuleCat.{w} Λ)).map (f.hom ▷ N.obj)
      rw [← Functor.LaxMonoidal.μ_natural_left]
      have h : f ▷ N ≫ (inv ((sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app M') ⊗ₘ
          inv ((sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app N)) =
          (inv ((sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app M) ⊗ₘ
          inv ((sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app N)) ≫
          ((presheafToSheaf J (ModuleCat.{w} Λ)).map f.hom ▷ _) := by
        rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
        simp only [Category.comp_id, Category.id_comp]
        congr 1
        have nat := (sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.naturality f
        refine (cancel_epi ((sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app M)).1 ?_
        simp only [Functor.comp_map, Functor.id_map] at nat
        rw [IsIso.hom_inv_id_assoc, ← Category.assoc, ← nat]
        simp
      rw [reassoc_of% h]
      rfl)

end Lhs

open Stacks.PresheafOfModules in
/-- `S X ⊗ S Y ≅ S (X ⊗ Y)` (Stacks 0GMW), natural in `X`. -/
noncomputable def moduleSheafSTensorIso (Y : Cᵒᵖ ⥤ ModuleCat.{w} Λ) :
    moduleSheafS J O a ⋙ (Stacks.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w, w, w} O).flip.obj
        ((moduleSheafS J O a).obj Y) ≅
      tensorRight Y ⋙ moduleSheafS J O a :=
  NatIso.ofComponents
    (fun X => (PresheafOfModules.sheafificationTensorIso.{v₁, u₁, w, w, w} J a).app
        ((ofFunctor.{w} Λ).obj X, (ofFunctor.{w} Λ).obj Y) ≪≫
      (PresheafOfModules.sheafification (toRingCatMap J a)).mapIso (tensorObjOfFunctorIso X Y))
    (fun {X X'} f => by
      have h1 := (PresheafOfModules.sheafificationTensorIso.{v₁, u₁, w, w, w} J a).hom.naturality
          (X := ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj X,
            (Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj Y))
          (Y := ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj X',
            (Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj Y))
          ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).map f, 𝟙 _)
      have h1' : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w, w, w} O).map
            ((moduleSheafS J O a).map f)).app ((moduleSheafS J O a).obj Y) ≫
          ((PresheafOfModules.sheafificationTensorIso.{v₁, u₁, w, w, w} J a).hom.app
            ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj X',
              (Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj Y)) =
          (PresheafOfModules.sheafificationTensorIso.{v₁, u₁, w, w, w} J a).hom.app
            ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj X,
              (Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj Y) ≫
          (PresheafOfModules.sheafification (toRingCatMap J a)).map
            (PresheafOfModules.tensorHom ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).map f)
              (𝟙 ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj Y))) :=
        (congrArg (· ≫ _) (uncurry_prod_map_id (PresheafOfModules.moduleSheafification.{v₁, u₁, w, w} J a)
          (Stacks.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w, w, w} O) ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).map f)
          ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj Y))).symm.trans
          (h1.trans (congrArg (fun t => (PresheafOfModules.sheafificationTensorIso.{v₁, u₁, w, w, w} J a).hom.app
            ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj X,
              (Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj Y) ≫
            (PresheafOfModules.sheafification (toRingCatMap J a)).map t)
            (PresheafOfModules.tensorBifunctor_uncurry_map (O := (Functor.const Cᵒᵖ).obj (CommRingCat.of Λ))
              ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).map f)
              (𝟙 ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj Y)))))
      have hτ : PresheafOfModules.tensorHom ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).map f)
              (𝟙 ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj Y)) ≫
            (tensorObjOfFunctorIso X' Y).hom =
          (tensorObjOfFunctorIso X Y).hom ≫
            (Stacks.PresheafOfModules.ofFunctor.{w} Λ).map (f ▷ Y) :=
        PresheafOfModules.tensorObj_hom_ext (fun U x y => rfl)
      change ((Stacks.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w, w, w} O).map
            ((moduleSheafS J O a).map f)).app ((moduleSheafS J O a).obj Y) ≫
          ((PresheafOfModules.sheafificationTensorIso.{v₁, u₁, w, w, w} J a).hom.app
            ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj X',
              (Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj Y) ≫
            (PresheafOfModules.sheafification (toRingCatMap J a)).map
              (tensorObjOfFunctorIso X' Y).hom) =
          ((PresheafOfModules.sheafificationTensorIso.{v₁, u₁, w, w, w} J a).hom.app
            ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj X,
              (Stacks.PresheafOfModules.ofFunctor.{w} Λ).obj Y) ≫
            (PresheafOfModules.sheafification (toRingCatMap J a)).map
              (tensorObjOfFunctorIso X Y).hom) ≫
          (PresheafOfModules.sheafification (toRingCatMap J a)).map
            ((Stacks.PresheafOfModules.ofFunctor.{w} Λ).map (f ▷ Y))
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) h1').trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine Eq.trans (congrArg (_ ≫ ·) ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
        ((congrArg (PresheafOfModules.sheafification (toRingCatMap J a)).map hτ).trans
          (CategoryTheory.Functor.map_comp _ _ _)))) ?_
      exact (Category.assoc _ _ _).symm)

section Rhs

/-- `E.inverse ≅ P ⋙ S`. -/
noncomputable def inverseIsoS :
    (Stacks.ConstantRingModules.moduleSheafEquivalence.{w} Λ J (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
      (constMap J O a)).inverse ≅
      sheafToPresheaf J (ModuleCat.{w} Λ) ⋙ moduleSheafS J O a :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (asIso (sheafificationAdjunction J (ModuleCat.{w} Λ)).counit).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (moduleSheafSIso J O a)

/-- Right-hand side of the comparison. -/
noncomputable def rhsIso (N : Sheaf J (ModuleCat.{w} Λ)) :
    (Stacks.ConstantRingModules.moduleSheafEquivalence.{w} Λ J (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
      (constMap J O a)).inverse ⋙
      (Stacks.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w, w, w} O).flip.obj
        ((Stacks.ConstantRingModules.moduleSheafEquivalence.{w} Λ J (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
      (constMap J O a)).inverse.obj N) ≅
    sheafToPresheaf J (ModuleCat.{w} Λ) ⋙ tensorRight N.obj ⋙ moduleSheafS J O a :=
  Functor.isoWhiskerRight (inverseIsoS J O a) _ ≪≫
    Functor.isoWhiskerLeft _ ((Stacks.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w, w, w} O).flip.mapIso
      (((Stacks.ConstantRingModules.moduleSheafEquivalence.{w} Λ J (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
      (constMap J O a)).inverse.mapIso
        (asIso ((sheafificationAdjunction J (ModuleCat.{w} Λ)).counit.app N)).symm) ≪≫
        (moduleSheafSIso J O a).app N.obj)) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (moduleSheafSTensorIso J O a N.obj)

section Lhs'
attribute [local instance] Sheaf.monoidalCategory
variable [(J.W (A := ModuleCat.{w} Λ)).IsMonoidal]

/-- Compatibility of tensoring with `N` and the equivalence between sheaves of `Λ`-modules and sheaves of modules over the constant ring sheaf: the two composites are naturally isomorphic. -/
theorem nonempty_aux (N : Sheaf J (ModuleCat.{w} Λ)) :
    Nonempty (tensorRight N ⋙
        (Stacks.ConstantRingModules.moduleSheafEquivalence.{w} Λ J (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
      (constMap J O a)).inverse ≅
      (Stacks.ConstantRingModules.moduleSheafEquivalence.{w} Λ J (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
      (constMap J O a)).inverse ⋙
        (Stacks.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w, w, w}
          O).flip.obj ((Stacks.ConstantRingModules.moduleSheafEquivalence.{w} Λ J (R := Stacks.SheafOfModules.Tensor.ringSheaf O)
      (constMap J O a)).inverse.obj N)) :=
  ⟨Functor.isoWhiskerRight (tensorRightSheafIso J N) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (moduleSheafSIso J O a)) ≪≫
    (rhsIso J O a N).symm⟩
end Lhs'

end Rhs

end ModuleSheafTensor

end ModuleSheafTensorAux

section ModuleSheafEquivalence

open CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {Λ : Type w} [CommRing Λ] (O : Sheaf J CommRingCat.{w})
  (α : Stacks.PresheafOfModules.constRing (C := C) Λ ⟶
    (Stacks.SheafOfModules.Tensor.ringSheaf O).obj)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.HasSheafCompose (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
  [HasWeakSheafify J (ModuleCat.{w} Λ)]
  [(J.W (A := ModuleCat.{w} Λ)).IsMonoidal]

attribute [local instance] Sheaf.monoidalCategory in
/-- **The equivalence `Mod(O) ≌ Sh(C, Λ)` for a sheafification `O` of the constant ring `Λ`
carries `- ⊗ N` to `- ⊗_O Φ N`** (Stacks 0GMW). -/
theorem nonempty_moduleSheafEquivalence_inverse_tensorRight_iso (N : Sheaf J (ModuleCat.{w} Λ)) :
    Nonempty (tensorRight N ⋙
        (Stacks.ConstantRingModules.moduleSheafEquivalence.{w} Λ J α).inverse ≅
      (Stacks.ConstantRingModules.moduleSheafEquivalence.{w} Λ J α).inverse ⋙
        (Stacks.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w, w, w}
          O).flip.obj ((Stacks.ConstantRingModules.moduleSheafEquivalence.{w} Λ J
            α).inverse.obj N)) := by
  obtain ⟨a, rfl⟩ : ∃ a : (Functor.const Cᵒᵖ).obj (CommRingCat.of Λ) ⟶ O.obj,
      toRingCatMap J a = α :=
    ⟨{ app := fun X => CommRingCat.ofHom (α.app X).hom
       naturality := fun X Y f => by
         ext x; exact congrArg (fun g => g.hom x) (α.naturality f) }, rfl⟩
  exact nonempty_aux J O a N

end ModuleSheafEquivalence

end PR2
end ChowlaDraft
