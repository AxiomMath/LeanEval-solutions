module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroL1Glue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroSlices
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroL1Ring
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Isomorphism
public import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Descent.DescentLocusComparison0BF1
public import StacksFrontier.AlgebraicGeometry.AmpleLimit.Basic
public import StacksFrontier.AlgebraicGeometry.Cohomology.SchemeOpenRestriction.Basic

set_option maxSynthPendingDepth 3

/-!
# Affine reductions for line bundles on products over a field

Auxiliary lemmas for the `PicZeroL1*` files, on a product `X ⊗ Y` of proper `L`-schemes: residue
fields at maximal ideals, restriction of cohomology vanishing to open subschemes, the pullback square
of the product, and a fibrewise criterion for cohomology vanishing of a line bundle over an affine
open of `X`.

## Main results
* `KLOS.AV.exists_iso_residueField_of_maximal` : the residue field at a maximal ideal over an
  algebraically closed field `L` is isomorphic to `L`.
* `KLOS.AV.cohVanishOn_of_restrict` : cohomology vanishing on an open can be checked after restriction.
* `KLOS.AV.isPullback_fst_snd` : the underlying square of `X ⊗ Y` is a pullback of the structure maps.
* `KLOS.AV.cohVanishOn_preimage_of_fibres'` : vanishing of cohomology of a line bundle on `X ⊗ Y`
  over the preimage of an affine open `V ⊆ X` follows from vanishing on all `L`-point fibres over `V`.

## References
* [Mumford, *Abelian varieties*, §5 (seesaw / cohomology and base change)]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u
namespace KLOS.AV
variable {L : Type u} [Field L]

theorem exists_iso_residueField_of_maximal [IsAlgClosed L] {A : Type u} [CommRing A]
    (q : Spec (.of A) ⟶ Spec (.of L)) [LocallyOfFiniteType q] (m : Ideal A) [m.IsMaximal] :
    ∃ σ : Spec (.of L) ⟶ Spec (.of m.ResidueField), IsIso σ ∧
      σ ≫ Spec.map (CommRingCat.ofHom (algebraMap A m.ResidueField)) ≫ q = 𝟙 _ := by
  obtain ⟨r, hr⟩ : ∃ r : CommRingCat.of L ⟶ CommRingCat.of A, Spec.map r = q :=
    ⟨Spec.preimage q, Spec.map_preimage q⟩
  have hft : r.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hr]; infer_instance
  letI : Algebra L A := r.hom.toAlgebra
  haveI : Algebra.FiniteType L A := hft
  letI : Algebra L m.ResidueField := inferInstance
  haveI : IsScalarTower L A m.ResidueField := inferInstance
  have hsurj : Function.Surjective (algebraMap A m.ResidueField) :=
    Ideal.algebraMap_residueField_surjective m
  haveI : Algebra.FiniteType L m.ResidueField :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom L A m.ResidueField) hsurj
  haveI : Module.Finite L m.ResidueField := finite_of_finite_type_of_isJacobsonRing L _
  have hbij : Function.Bijective (algebraMap L m.ResidueField) := by
    exact ⟨(algebraMap L m.ResidueField).injective, IsSepClosed.algebraMap_surjective L m.ResidueField⟩
  let e : L ≃+* m.ResidueField := RingEquiv.ofBijective (algebraMap L m.ResidueField) hbij
  haveI : IsIso (CommRingCat.ofHom (e.symm : m.ResidueField →+* L)) :=
    (RingEquiv.toCommRingCatIso e.symm).isIso_hom
  refine ⟨Spec.map (CommRingCat.ofHom (e.symm : m.ResidueField →+* L)), inferInstance, ?_⟩
  rw [← hr, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  show e.symm (algebraMap A m.ResidueField (algebraMap L A x)) = x
  rw [← IsScalarTower.algebraMap_apply]
  exact e.symm_apply_apply x

theorem cohVanishOn_of_restrict {P : Scheme.{u}} (F : P.Modules) (U : P.Opens)
    (h : ∀ n, IsZero (((moduleGlobalSections U.toScheme).rightDerived n).obj
      ((Scheme.Modules.restrictFunctor U.ι).obj F))) : CohVanishOn F U := by
  intro n
  refine (Stacks.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
    P.ringCatSheaf U n F).2 ?_
  refine ((Stacks.Cohomology.SchemeOpenRestriction.hfunctorRestrictNatIso P U n).app F).isZero_iff.2 ?_
  exact (Stacks.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
    (U.toScheme).ringCatSheaf ⊤ n _).1 (h n)

theorem isPullback_fst_snd (X Y : Ob L) :
    IsPullback (fst X Y).left (snd X Y).left X.hom Y.hom :=
  IsPullback.of_hasPullback X.hom Y.hom

theorem isPullback_sliceY (X Y : Ob L) (x : 𝟙_ (Ob L) ⟶ X) :
    IsPullback (sliceY X (Y := Y) x).left Y.hom (fst X Y).left x.left := by
  have h1 : IsPullback (snd X Y).left (fst X Y).left Y.hom X.hom := (isPullback_fst_snd X Y).flip
  have hx : x.left ≫ X.hom = 𝟙 _ := by
    simpa using Over.w x
  have h2 : IsPullback (𝟙 Y.left) Y.hom Y.hom (𝟙 (Spec (.of L))) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have e1 : (sliceY X (Y := Y) x).left ≫ (snd X Y).left = 𝟙 _ := by
    rw [← Over.comp_left]; simp [sliceY]
  refine IsPullback.of_right ?_ ?_ h1
  · rw [e1, hx]; exact h2
  · rw [← Over.comp_left]
    simp [sliceY]

theorem exists_fibre_iso {X Y : Ob L} {T Zp : Scheme.{u}} (ξ : T ⟶ X.left) (σ : Spec (.of L) ⟶ T)
    [IsIso σ] (hσ : σ ≫ ξ ≫ X.hom = 𝟙 _) (fpp : Zp ⟶ T) (gpp : Zp ⟶ (X ⊗ Y).left)
    (h : IsPullback gpp fpp (fst X Y).left ξ) (x : 𝟙_ (Ob L) ⟶ X) (hx : x.left = σ ≫ ξ) :
    ∃ e : Y.left ≅ Zp, e.hom ≫ gpp = (sliceY X (Y := Y) x).left := by
  have hA : IsPullback gpp (fpp ≫ inv σ) (fst X Y).left (σ ≫ ξ) :=
    h.of_iso (Iso.refl _) (Iso.refl _) (asIso σ).symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp)
  have hB := isPullback_sliceY X Y x
  rw [hx] at hB
  exact ⟨IsPullback.isoIsPullback _ _ hB hA, IsPullback.isoIsPullback_hom_fst _ _ hB hA⟩


theorem subsingleton_rightDerived_of_iso {Y Zp : Scheme.{u}} (e : Y ≅ Zp) (G : Zp.Modules)
    [G.IsQuasicoherent] (n : ℕ)
    (h : Subsingleton (((moduleGlobalSections Y).rightDerived n).obj
      ((Scheme.Modules.pullback e.hom).obj G))) :
    Subsingleton (((moduleGlobalSections Zp).rightDerived n).obj G) := by
  have i1 := Stacks.Cohomology.AffineComparison.cohomologyIsoPushforward e.hom
    ((Scheme.Modules.pullback e.hom).obj G) n
  have i2 := ((moduleGlobalSections Zp).rightDerived n).mapIso
    (Stacks.ClosedImmersion.unitIsoOfIsIso e.hom G)
  have : Subsingleton (((moduleGlobalSections Zp).rightDerived n).obj
      ((Scheme.Modules.pushforward e.hom).obj ((Scheme.Modules.pullback e.hom).obj G))) :=
    haveI : Subsingleton ((ModuleCat.restrictScalars e.hom.appTop.hom).obj
        (((moduleGlobalSections Y).rightDerived n).obj
          ((Scheme.Modules.pullback e.hom).obj G))) := h
    (i1.toLinearEquiv.symm.toEquiv).subsingleton
  exact i2.toLinearEquiv.toEquiv.subsingleton

theorem subsingleton_rightDerived_of_modIso {Y : Scheme.{u}} {G G' : Y.Modules} (e : G ≅ G') (n : ℕ)
    (h : Subsingleton (((moduleGlobalSections Y).rightDerived n).obj G')) :
    Subsingleton (((moduleGlobalSections Y).rightDerived n).obj G) :=
  (((moduleGlobalSections Y).rightDerived n).mapIso e).toLinearEquiv.toEquiv.subsingleton

section Main

variable [IsAlgClosed L] {X Y : Ob L} [IsProper X.hom] [IsProper Y.hom]

instance isProper_fst_left : IsProper (fst X Y).left :=
  MorphismProperty.of_isPullback (isPullback_fst_snd X Y).flip (inferInstanceAs (IsProper Y.hom))

instance isProper_tensor_hom : IsProper (X ⊗ Y).hom := by
  rw [← Over.w (fst X Y)]
  infer_instance

theorem isLocallyNoetherian_left_aux (Z : Ob L) [IsProper Z.hom] : IsLocallyNoetherian Z.left :=
  LocallyOfFiniteType.isLocallyNoetherian Z.hom

theorem cohVanishOn_preimage_of_fibres' (Q : LineBundle (X ⊗ Y)) (V : X.left.Opens)
    (hV : IsAffineOpen V)
    (h : ∀ (x : 𝟙_ (Ob L) ⟶ X) (n : ℕ), Set.range x.left ⊆ V →
      Subsingleton (Stacks.CechKunneth.cohomologyK Y.hom (Q.pullback (sliceY X x)).M n)) :
    CohVanishOn Q.M ((fst X Y).left ⁻¹ᵁ V) := by
  haveI := isLocallyNoetherian_left_aux X
  haveI := isLocallyNoetherian_left_aux (X ⊗ Y)
  set p := (fst X Y).left with hp
  set U := p ⁻¹ᵁ V with hU
  refine cohVanishOn_of_restrict Q.M U fun n => ?_
  refine (((moduleGlobalSections U.toScheme).rightDerived n).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app Q.M)).isZero_iff.2 ?_
  let F : U.toScheme.Modules := (Scheme.Modules.pullback U.ι).obj Q.M
  let f : U.toScheme ⟶ Spec (.of Γ(X.left, V)) := (p ∣_ V) ≫ hV.isoSpec.hom
  haveI : IsNoetherianRing Γ(X.left, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  haveI : IsProper f := by
    haveI : IsProper (p ∣_ V) := inferInstance
    exact inferInstanceAs (IsProper ((p ∣_ V) ≫ hV.isoSpec.hom))
  haveI : Stacks.SheafOfModules.IsInvertible (X ⊗ Y).left.sheaf.obj
      (X ⊗ Y).left.ringCatSheaf.property Q.M := Q.inv
  let M : (X ⊗ Y).left.Modules := Q.M
  haveI : M.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible (X ⊗ Y).left M
  haveI : F.IsCoherent := isCoherent_pullback U.ι M
  haveI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  haveI : Flat p := by
    haveI : Flat Y.hom := inferInstance
    exact MorphismProperty.of_isPullback (isPullback_fst_snd X Y).flip this
  haveI : Flat f := by
    haveI : Flat (p ∣_ V) := inferInstance
    exact inferInstanceAs (Flat ((p ∣_ V) ≫ hV.isoSpec.hom))
  haveI : Stacks.SheafOfModules.IsInvertible U.toScheme.presheaf U.toScheme.ringCatSheaf.2 F :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _
      (Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback U.ι Q.M
        (h := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ Q.inv))
  have hflat : IsFlatOver f.toLRSHom.toShHom F :=
    DescentLocusComparison.isFlatOver_of_isInvertible f F
  refine isZero_rightDerived_of_closed_fibres f F hflat ?_ n
  intro m hm Zp fp gp hpb i
  let A := Γ(X.left, V)
  let ξ : Spec (.of m.ResidueField) ⟶ X.left :=
    Spec.map (CommRingCat.ofHom (algebraMap A m.ResidueField)) ≫ hV.isoSpec.inv ≫ V.ι
  have hpb1 : IsPullback gp fp (p ∣_ V)
      (Spec.map (CommRingCat.ofHom (algebraMap A m.ResidueField)) ≫ hV.isoSpec.inv) :=
    hpb.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) hV.isoSpec.symm (by simp) (by simp)
      (by simp [f]) (by simp)
  have hpb2 : IsPullback (gp ≫ U.ι) fp p ξ := by
    have := hpb1.paste_horiz (isPullback_morphismRestrict p V).flip
    simpa [ξ] using this
  haveI : LocallyOfFiniteType (hV.isoSpec.inv ≫ V.ι ≫ X.hom) := inferInstance
  obtain ⟨σ, hσiso, hσ⟩ := exists_iso_residueField_of_maximal (L := L) (A := A)
    (hV.isoSpec.inv ≫ V.ι ≫ X.hom) m
  have hσ' : σ ≫ ξ ≫ X.hom = 𝟙 _ := by simpa [ξ] using hσ
  let x : 𝟙_ (Ob L) ⟶ X := Over.homMk (σ ≫ ξ) (by simpa using hσ')
  have hxl : x.left = σ ≫ ξ := rfl
  have hrange : Set.range x.left ⊆ V := by
    have hx2 : x.left = (σ ≫ Spec.map (CommRingCat.ofHom (algebraMap A m.ResidueField)) ≫
        hV.isoSpec.inv) ≫ V.ι := by simp [hxl, ξ]
    rw [hx2]
    rintro _ ⟨t, rfl⟩
    rw [← Scheme.Opens.range_ι V]
    exact ⟨_, rfl⟩
  obtain ⟨e, he⟩ := exists_fibre_iso (X := X) (Y := Y) ξ σ hσ' fp (gp ≫ U.ι) hpb2 x hxl
  have hx : Subsingleton (((moduleGlobalSections Y.left).rightDerived i).obj
      ((Scheme.Modules.pullback (sliceY X (Y := Y) x).left).obj M)) := h x i hrange
  let G : Zp.Modules := (Scheme.Modules.pullback gp).obj F
  refine subsingleton_rightDerived_of_iso e G i ?_
  refine subsingleton_rightDerived_of_modIso ?_ i hx
  exact ((Scheme.Modules.pullbackComp e.hom gp).app F) ≪≫
    ((Scheme.Modules.pullbackComp (e.hom ≫ gp) U.ι).app M) ≪≫
    ((Scheme.Modules.pullbackCongr (by rw [Category.assoc, he])).app M)
