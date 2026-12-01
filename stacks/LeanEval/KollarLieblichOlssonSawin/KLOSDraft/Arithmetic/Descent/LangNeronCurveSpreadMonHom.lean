module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.NeronTranslate
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FibreYoneda

set_option maxSynthPendingDepth 3

/-!
# A morphism of abelian schemes that is multiplicative on generic points is a homomorphism
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  KLOS.Neron KLOS.Neron.Spec
open scoped CategoryTheory.MonObj
open CartesianMonoidalCategory

universe u

namespace KLOS.Descent

section

variable {A' K' : Type u} [CommRing A'] [IsDomain A'] [Field K'] [Algebra A' K']
  [IsFractionRing A' K']

theorem isDominant_algebraMap_frac :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A' K'))) := by
  rw [isDominant_iff, denseRange_iff_closure_range]
  apply Set.eq_univ_of_univ_subset
  have h1 : closure {genericPoint (Spec (CommRingCat.of A'))} = Set.univ :=
    (genericPoint_spec (Spec (CommRingCat.of A'))).def
  rw [← h1]
  refine closure_mono (Set.singleton_subset_iff.2 ⟨IsLocalRing.closedPoint K', ?_⟩)
  rw [genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  ext x
  show x ∈ Ideal.comap (algebraMap A' K') (IsLocalRing.maximalIdeal _) ↔ x ∈ (⊥ : Ideal A')
  rw [Ideal.mem_comap, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, Ideal.mem_bot,
    map_eq_zero_iff _ (IsFractionRing.injective A' K')]

theorem eq_of_generic_pts {P : Over (Spec (CommRingCat.of A'))} [GrpObj P]
    [IsSeparated P.hom]
    (Z : Over (Spec (CommRingCat.of A'))) [Flat Z.hom] [IsReduced Z.left] (a b : Z ⟶ P)
    (h : ∀ (R : Type u) [CommRing R] (θ : K' →+* R)
      (z : (Over.mk (Spec.map (CommRingCat.ofHom (θ.comp (algebraMap A' K')))) :
        Over (Spec (CommRingCat.of A'))) ⟶ Z), z ≫ a = z ≫ b) : a = b := by
  set g := Spec.map (CommRingCat.ofHom (algebraMap A' K')) with hg
  haveI := isDominant_algebraMap_frac (A' := A') (K' := K')
  haveI : IsSchemeTheoreticallyDominant g := .of_isDominant _
  haveI : IsDominant (pullback.fst Z.hom g) := inferInstance
  refine Over.OverMorphism.ext ?_
  refine ext_of_isDominant_of_isSeparated P.hom (by simp) (pullback.fst Z.hom g) ?_
  refine hom_ext_ring _ _ fun R _ x => ?_
  set θ : K' →+* R := (Spec.preimage (x ≫ pullback.snd Z.hom g)).hom with hθ
  have hs : Spec.map (CommRingCat.ofHom θ) = x ≫ pullback.snd Z.hom g := Spec.map_preimage _
  have hz : Spec.map (CommRingCat.ofHom (θ.comp (algebraMap A' K'))) =
      (x ≫ pullback.fst Z.hom g) ≫ Z.hom := by
    have : Spec.map (CommRingCat.ofHom (θ.comp (algebraMap A' K'))) =
        Spec.map (CommRingCat.ofHom θ) ≫ g := by
      rw [hg, ← Spec.map_comp]; rfl
    rw [this, hs, Category.assoc, Category.assoc, ← pullback.condition]
  have := congrArg Over.Hom.left (h R θ (Over.homMk (x ≫ pullback.fst Z.hom g) hz.symm))
  simpa using this

end

variable {A' K' : Type u} [CommRing A'] [IsDomain A'] [Field K'] [Algebra A' K']
  [IsFractionRing A' K']

theorem isMonHom_of_generic_pts
    (X P : Over (Spec (CommRingCat.of A'))) [GrpObj X] [GrpObj P] [IsCommMonObj X] [IsCommMonObj P]
    [IsAbelianScheme X] [IsAbelianScheme P] (F : X ⟶ P)
    (hmul : ∀ (R : Type u) [CommRing R] (θ : K' →+* R)
      (x y : PtsAt X (θ.comp (algebraMap A' K'))), (x * y) ≫ F = (x ≫ F) * (y ≫ F))
    (hone : ∀ (R : Type u) [CommRing R] (θ : K' →+* R),
      (1 : PtsAt X (θ.comp (algebraMap A' K'))) ≫ F = 1) :
    IsMonHom F := by
  haveI : IsSeparated P.hom := inferInstance
  haveI hsm : Smooth X.hom := abelianScheme_smooth' X
  haveI hS : IsReduced (Spec (CommRingCat.of A')) := inferInstance
  haveI : IsReduced X.left := isReduced_of_smooth_of_isReduced X.hom
  haveI : Flat (X ⊗ X).hom := by
    rw [CategoryTheory.Over.tensorObj_hom]; infer_instance
  haveI : Smooth (X ⊗ X).hom := by
    rw [CategoryTheory.Over.tensorObj_hom]; infer_instance
  haveI : IsReduced (X ⊗ X).left := isReduced_of_smooth_of_isReduced (X ⊗ X).hom
  haveI : Flat (𝟙_ (Over (Spec (CommRingCat.of A')))).hom := by
    rw [CategoryTheory.Over.tensorUnit_hom]
    haveI : IsOpenImmersion (𝟙 (Spec (CommRingCat.of A'))) := inferInstance
    infer_instance
  haveI : IsReduced (𝟙_ (Over (Spec (CommRingCat.of A')))).left := hS
  refine ⟨?_, ?_⟩
  · apply eq_of_generic_pts (K' := K')
    intro R _ θ z
    have hz : z = CartesianMonoidalCategory.toUnit _ := Subsingleton.elim _ _
    have e1 : (z ≫ MonObj.one : PtsAt X (θ.comp (algebraMap A' K'))) = 1 := by
      rw [Hom.one_def, hz]
    have e2 : (z ≫ MonObj.one : PtsAt P (θ.comp (algebraMap A' K'))) = 1 := by
      rw [Hom.one_def, hz]
    rw [← Category.assoc, e1, e2, hone]
  · apply eq_of_generic_pts (K' := K')
    intro R _ θ z
    have e1 : (z ≫ MonObj.mul : PtsAt X (θ.comp (algebraMap A' K'))) =
        (z ≫ CartesianMonoidalCategory.fst _ _) * (z ≫ CartesianMonoidalCategory.snd _ _) := by
      rw [Hom.mul_def]; congr 1; exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    have e2 : (z ≫ (F ⊗ₘ F) ≫ MonObj.mul : PtsAt P (θ.comp (algebraMap A' K'))) =
        ((z ≫ CartesianMonoidalCategory.fst _ _) ≫ F) *
          ((z ≫ CartesianMonoidalCategory.snd _ _) ≫ F) := by
      have : z ≫ (F ⊗ₘ F) = CartesianMonoidalCategory.lift
          ((z ≫ CartesianMonoidalCategory.fst _ _) ≫ F)
          ((z ≫ CartesianMonoidalCategory.snd _ _) ≫ F) :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [← Category.assoc, this, Hom.mul_def]
    rw [← Category.assoc, e1, hmul, e2]

end KLOS.Descent

end
