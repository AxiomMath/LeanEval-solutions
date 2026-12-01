module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedEtale

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Exact functors, cokernel descents and images of idempotents

Generic leaf lemmas used to check that a map built from `cokernel.desc` and `Abelian.factorThruImage`
of an idempotent is a stalkwise isomorphism:

* `cokernelComparison_comp_map_desc`, `isIso_map_cokernel_desc_iff`: for `S` preserving the
  cokernel of `u`, `S.map (cokernel.desc u P hP)` is an isomorphism iff
  `cokernel.desc (S.map u) (S.map P) _` is;
* `PreservesImage.iso` (Mathlib) and the criterion `isIso_comp_preservesImageIso_hom_iff`;
* `AddCommGrpCat`: for an idempotent `e`, `isIso_iff_injective_range_eq_fixedPoints`;
* the stalk specialisations `isIso_smallEtaleStalkAb_map_cokernel_desc_iff`, `…_stalk_image…`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace ChowlaDraft

section Cokernel

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  (S : C ⥤ D) [S.Additive] [PreservesColimitsOfShape WalkingParallelPair S]
  {A B T : C} (u : A ⟶ B) (P : B ⟶ T) (hP : u ≫ P = 0)

/-- `S` applied to `cokernel.desc u P hP`, precomposed with the comparison map, is
`cokernel.desc (S.map u) (S.map P)`. -/
lemma cokernelComparison_comp_map_desc :
    cokernelComparison u S ≫ S.map (cokernel.desc u P hP) =
      cokernel.desc (S.map u) (S.map P) (by rw [← S.map_comp, hP, Functor.map_zero]) := by
  ext; simp [← S.map_comp]

/-- If `S` preserves the cokernel of `u`, then `S.map (cokernel.desc u P hP)` is an isomorphism iff
`cokernel.desc (S.map u) (S.map P) _` is. -/
lemma isIso_map_cokernel_desc_iff :
    IsIso (S.map (cokernel.desc u P hP)) ↔
      IsIso (cokernel.desc (S.map u) (S.map P) (by rw [← S.map_comp, hP, Functor.map_zero])) := by
  rw [← cokernelComparison_comp_map_desc S u P hP]
  exact (isIso_comp_left_iff (cokernelComparison u S) _).symm

/-- Variant with a precomposed isomorphism `i : X ≅ cokernel u`. -/
lemma isIso_map_iso_comp_cokernel_desc_iff {X : C} (i : X ≅ cokernel u) :
    IsIso (S.map (i.hom ≫ cokernel.desc u P hP)) ↔
      IsIso (cokernel.desc (S.map u) (S.map P) (by rw [← S.map_comp, hP, Functor.map_zero])) := by
  rw [S.map_comp]
  have : IsIso (S.map i.hom) := inferInstance
  rw [isIso_comp_left_iff _ _]
  exact isIso_map_cokernel_desc_iff S u P hP

end Cokernel

section Image

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  (S : C ⥤ D) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  {A : C} (e : A ⟶ A)

/-- `S` of the image of `e` is the image of `S e`; this is Mathlib's `Abelian.PreservesImage.iso`. -/
noncomputable abbrev mapImageIso : S.obj (Abelian.image e) ≅ Abelian.image (S.map e) :=
  Abelian.PreservesImage.iso S e

/-- `mapImageIso` is compatible with the factorization through the image of `e`. -/
@[reassoc (attr := simp)]
lemma map_factorThruImage_comp_mapImageIso_hom :
    S.map (Abelian.factorThruImage e) ≫ (mapImageIso S e).hom =
      Abelian.factorThruImage (S.map e) :=
  Abelian.PreservesImage.factorThruImage_iso_hom S e

/-- `mapImageIso` is compatible with the inclusion of the image of `e`. -/
@[reassoc (attr := simp)]
lemma mapImageIso_hom_comp_image_ι :
    (mapImageIso S e).hom ≫ Abelian.image.ι (S.map e) = S.map (Abelian.image.ι e) :=
  Abelian.PreservesImage.iso_hom_ι S e

/-- A map into `S.obj (image e)` is an isomorphism iff its composite with `mapImageIso` is. -/
lemma isIso_comp_mapImageIso_hom_iff {M : D} (f : M ⟶ S.obj (Abelian.image e)) :
    IsIso (f ≫ (mapImageIso S e).hom) ↔ IsIso f :=
  isIso_comp_right_iff f (mapImageIso S e).hom

end Image

section AddCommGrp

universe w

/-- The image of an idempotent endomorphism of abelian groups has `Abelian.image.ι e` with range
the fixed points `{a | e a = a}`. -/
lemma range_image_ι_eq_fixedPoints {A : AddCommGrpCat.{w}} (e : A ⟶ A) (he : e ≫ e = e) :
    Set.range (Abelian.image.ι e) = {a | e a = a} := by
  have hsurj : Function.Surjective (Abelian.factorThruImage e) :=
    (AddCommGrpCat.epi_iff_surjective _).1 inferInstance
  have hfac : ∀ a, Abelian.image.ι e (Abelian.factorThruImage e a) = e a := fun a => by
    rw [← ConcreteCategory.comp_apply, Abelian.image.fac]
  have hee : ∀ a, e (e a) = e a := fun a => by
    rw [← ConcreteCategory.comp_apply, he]
  ext b
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := hsurj y
    show e (Abelian.image.ι e (Abelian.factorThruImage e a)) = _
    rw [hfac, hee]
  · intro hb
    exact ⟨Abelian.factorThruImage e b, by rw [hfac]; exact hb⟩

/-- **Criterion for maps into the image of an idempotent.** For an idempotent `e` of abelian groups,
`f : M ⟶ image e` is an isomorphism iff `f ≫ image.ι e` is injective with range the fixed points
of `e`. -/
lemma isIso_iff_injective_range_eq_fixedPoints {A M : AddCommGrpCat.{w}} (e : A ⟶ A)
    (he : e ≫ e = e) (f : M ⟶ Abelian.image e) :
    IsIso f ↔ Function.Injective (f ≫ Abelian.image.ι e) ∧
      Set.range (f ≫ Abelian.image.ι e) = {a | e a = a} := by
  have hinj : Function.Injective (Abelian.image.ι e) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  rw [← range_image_ι_eq_fixedPoints e he, ConcreteCategory.isIso_iff_bijective]
  have hcomp : ∀ m, (f ≫ Abelian.image.ι e) m = Abelian.image.ι e (f m) := fun m =>
    ConcreteCategory.comp_apply _ _ _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b hab => h1 (hinj ?_), ?_⟩
    · simpa only [hcomp] using hab
    · ext b
      constructor
      · rintro ⟨m, rfl⟩
        exact ⟨f m, (hcomp m).symm⟩
      · rintro ⟨y, rfl⟩
        obtain ⟨m, rfl⟩ := h2 y
        exact ⟨m, hcomp m⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b hab => h1 ?_, fun y => ?_⟩
    · simp only [hcomp]; exact congrArg _ hab
    · have : Abelian.image.ι e y ∈ Set.range (f ≫ Abelian.image.ι e) := by rw [h2]; exact ⟨y, rfl⟩
      obtain ⟨m, hm⟩ := this
      exact ⟨m, hinj (by rw [← hcomp]; exact hm)⟩

end AddCommGrp

section Stalk

open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology

variable {X : Scheme.{u₁}} {Ω : Type u₁} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
  {A B T : Sheaf (smallEtaleTopology X) Ab.{u₁ + 1}}

/-- Stalk version of `isIso_map_cokernel_desc_iff`. -/
lemma isIso_smallEtaleStalkAb_map_cokernel_desc_iff (u : A ⟶ B) (P : B ⟶ T) (hP : u ≫ P = 0) :
    IsIso ((smallEtaleStalkAb x).map (cokernel.desc u P hP)) ↔
      IsIso (cokernel.desc ((smallEtaleStalkAb x).map u) ((smallEtaleStalkAb x).map P)
        (by rw [← Functor.map_comp, hP, Functor.map_zero])) :=
  isIso_map_cokernel_desc_iff (smallEtaleStalkAb x) u P hP

/-- Stalk version of `isIso_map_iso_comp_cokernel_desc_iff`. -/
lemma isIso_smallEtaleStalkAb_map_iso_comp_cokernel_desc_iff (u : A ⟶ B) (P : B ⟶ T)
    (hP : u ≫ P = 0) {Y : Sheaf (smallEtaleTopology X) Ab.{u₁ + 1}} (i : Y ≅ cokernel u) :
    IsIso ((smallEtaleStalkAb x).map (i.hom ≫ cokernel.desc u P hP)) ↔
      IsIso (cokernel.desc ((smallEtaleStalkAb x).map u) ((smallEtaleStalkAb x).map P)
        (by rw [← Functor.map_comp, hP, Functor.map_zero])) :=
  isIso_map_iso_comp_cokernel_desc_iff (smallEtaleStalkAb x) u P hP i

/-- The stalk of the image of `e` is the image of the stalk of `e`. -/
noncomputable abbrev smallEtaleStalkAbImageIso (e : A ⟶ A) :
    (smallEtaleStalkAb x).obj (Abelian.image e) ≅
      Abelian.image ((smallEtaleStalkAb x).map e) :=
  mapImageIso (smallEtaleStalkAb x) e

/-- Stalk version of `isIso_comp_mapImageIso_hom_iff`. -/
lemma isIso_smallEtaleStalkAb_comp_imageIso_hom_iff (e : A ⟶ A) {M : Ab.{u₁ + 1}}
    (f : M ⟶ (smallEtaleStalkAb x).obj (Abelian.image e)) :
    IsIso (f ≫ (smallEtaleStalkAbImageIso x e).hom) ↔ IsIso f :=
  isIso_comp_mapImageIso_hom_iff (smallEtaleStalkAb x) e f

end Stalk

end ChowlaDraft
