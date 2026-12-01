module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbPoints
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbFibreModule

set_option maxSynthPendingDepth 3

/-!
# Geometry of the fibre of the Hilbert family (S3c1)

For the family `Z ⊆ Ũ` over the identity point of `Spec K` and a point `t` of `Spec K`, the fibre
`X_t` of `Coh_{X/B}` is the algebraic space of `P = Ũ ×_K Spec κ(t)`, the fibre module is the
associated module of `j_* 𝒪_{Z_t}` for the closed immersion `j : Z_t ⟶ P`, and `L_t` is the
associated module of `H_P`.  This is the input of `twistedEuler_eq_finsum_cohomologyOverField_twist`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian

namespace KLOS.Descent.Lnt.G3

universe u

open AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "𝒯" => BigFppfOver.toScheme B S hS


section Geom

variable {Ut UK : BigFppfOver B S hS} (g : Ut ⟶ UK)
  (hg : IsFinitePresentation B S hS (schemeSpaceMap g).hom)
  (z : HilbertFamily (schemeSpaceMap g) (idTest (UK := UK)))

/-- The Coh object of the family `z` over the identity point. -/
abbrev hilbA : Space.CoherentObject (structureSheafQuotSituation (schemeSpaceMap g) hg).toCoherentSituation :=
  hilbertCohObject (schemeSpaceMap g) hg ⟨𝟙 _, z⟩

variable (t : (hilbA g hg z).testScheme)

/-- `Ũ ×_K Spec κ(t)` as an object of the site. -/
abbrev fibreP : BigFppfOver B S hS := pullback g ((hilbA g hg z).pointSchemeHom t)

theorem fibreP_isPullback :
    IsPullback (pullback.fst g ((hilbA g hg z).pointSchemeHom t))
      (pullback.snd g ((hilbA g hg z).pointSchemeHom t)) g ((hilbA g hg z).pointSchemeHom t) :=
  IsPullback.of_hasPullback _ _

theorem fibreP_hf : schemeSpaceMap g ≫ (Iso.refl (schemeSpace UK)).hom =
    (Iso.refl (schemeSpace Ut)).hom ≫
      (structureSheafQuotSituation (schemeSpaceMap g) hg).toCoherentSituation.f := by
  simp
  rfl

theorem fibreP_hh : schemeSpaceMap ((hilbA g hg z).pointSchemeHom t) ≫ (Iso.refl (schemeSpace UK)).hom =
    ((hilbA g hg z).pointTest t).hom := by
  simp only [Space.CoherentObject.pointTest, Iso.refl_hom, Category.comp_id]
  apply ObjectProperty.hom_ext
  rfl

/-- The identification `h_P ≅ X_t`. -/
def fibreE : schemeSpace (fibreP g hg z t) ≅ (hilbA g hg z).fibreSpace t :=
  fibreIso (hilbA g hg z) t (pullback.fst g ((hilbA g hg z).pointSchemeHom t))
    (pullback.snd g ((hilbA g hg z).pointSchemeHom t)) g ((hilbA g hg z).pointSchemeHom t)
    (fibreP_isPullback g hg z t) (Iso.refl _) (Iso.refl _) (fibreP_hf g hg) (fibreP_hh g hg z t)

theorem exists_closedImmersion_fibre {Uz : BigFppfOver B S hS} (i : Uz ⟶ Ut)
    (hi : IsClosedImmersion ((𝒯).map i)) (Zt : Scheme.{u}) (gt : Zt ⟶ (𝒯).obj Uz)
    (ft : Zt ⟶ Spec (.of ((hilbA g hg z).testScheme.residueField t)))
    (hsq : IsPullback gt ft ((𝒯).map (i ≫ g))
      ((hilbA g hg z).testScheme.fromSpecResidueField t)) :
    ∃ j : Zt ⟶ (𝒯).obj (fibreP g hg z t), IsClosedImmersion j ∧
      j ≫ (𝒯).map (pullback.fst g ((hilbA g hg z).pointSchemeHom t)) = gt ≫ (𝒯).map i ∧
      j ≫ (𝒯).map (pullback.snd g ((hilbA g hg z).pointSchemeHom t)) = ft ∧
      IsPullback gt j ((𝒯).map i) ((𝒯).map (pullback.fst g ((hilbA g hg z).pointSchemeHom t))) := by
  have hP := (fibreP_isPullback g hg z t).map (𝒯)
  have hw : (gt ≫ (𝒯).map i) ≫ (𝒯).map g =
      ft ≫ (𝒯).map ((hilbA g hg z).pointSchemeHom t) := by
    rw [Category.assoc, ← Functor.map_comp]
    exact hsq.w
  let j := hP.lift (gt ≫ (𝒯).map i) ft hw
  have h1 : j ≫ (𝒯).map (pullback.fst g ((hilbA g hg z).pointSchemeHom t)) = gt ≫ (𝒯).map i :=
    hP.lift_fst _ _ _
  have h2 : j ≫ (𝒯).map (pullback.snd g ((hilbA g hg z).pointSchemeHom t)) = ft :=
    hP.lift_snd _ _ _
  have hL : IsPullback gt j ((𝒯).map i) ((𝒯).map (pullback.fst g ((hilbA g hg z).pointSchemeHom t))) := by
    refine (IsPullback.of_right (h₁₁ := j) (v₁₁ := gt) (v₁₂ := (𝒯).map (pullback.fst g ((hilbA g hg z).pointSchemeHom t)))
      (h₂₁ := (𝒯).map i) ?_ h1 hP.flip).flip
    rw [h2]
    rw [← Functor.map_comp]
    exact hsq.flip
  refine ⟨j, ?_, h1, h2, hL⟩
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hL hi

/-- `h_Ũ ≅ X_T` for `T` the identity point, as algebraic spaces. -/
def fibreBeta : schemeSpace Ut ≅ (structureSheafQuotSituation (schemeSpaceMap g) hg).toCoherentSituation.space
    (hilbA g hg z).T :=
  ObjectProperty.isoMk (IsAlgebraicSpace B S hS) (baseChangeIso g)

theorem fibreBeta_hom_projection :
    (fibreBeta g hg z).hom ≫ Space.baseChangeProjection
      (structureSheafQuotSituation (schemeSpaceMap g) hg).toCoherentSituation.f (hilbA g hg z).T =
      𝟙 _ := by
  apply ObjectProperty.hom_ext
  exact IsIso.inv_hom_id (pullback.fst (schemeSpaceMap g).hom (idTest (UK := UK)).hom)

theorem fibreBeta_hom_inclusion :
    (fibreBeta g hg z).hom ≫ Space.baseChangeInclusion
      (structureSheafQuotSituation (schemeSpaceMap g) hg).toCoherentSituation.f (hilbA g hg z).T =
      schemeSpaceMap g := by
  apply ObjectProperty.hom_ext
  exact baseChangeIso_hom_snd g

theorem fibreE_hom_relativeMap :
    (fibreE g hg z t).hom ≫ (structureSheafQuotSituation (schemeSpaceMap g) hg).toCoherentSituation.relativeMap
        ((hilbA g hg z).pointTestHom t) =
      schemeSpaceMap (pullback.fst g ((hilbA g hg z).pointSchemeHom t)) ≫ (fibreBeta g hg z).hom := by
  apply Space.baseChange_hom_ext
  · simp only [Category.assoc, Space.baseChangeMap_comp_projection, fibreBeta_hom_projection,
      Category.comp_id]
    exact IsPullback.isoIsPullback_hom_fst _ _ _ _
  · simp only [Category.assoc, Space.baseChangeMap_comp_inclusion]
    have a : (fibreE g hg z t).hom ≫ Space.baseChangeInclusion
        (structureSheafQuotSituation (schemeSpaceMap g) hg).toCoherentSituation.f
        ((hilbA g hg z).pointTest t) =
        schemeSpaceMap (pullback.snd g ((hilbA g hg z).pointSchemeHom t)) :=
      fibreIso_hom_projection (hilbA g hg z) t (fibreP_isPullback g hg z t) (Iso.refl _)
      (Iso.refl _) (fibreP_hf g hg) (fibreP_hh g hg z t)
    have b := fibreBeta_hom_inclusion g hg z
    rw [← Category.assoc (fibreE g hg z t).hom, a, b]
    apply ObjectProperty.hom_ext
    show yoneda.map _ ≫ yoneda.map _ = yoneda.map _ ≫ yoneda.map _
    exact ((yoneda.map_comp _ _).symm.trans
      (congrArg yoneda.map pullback.condition.symm)).trans (yoneda.map_comp _ _)

/-- General form of `fibreF_iso`, for an arbitrary Hilbert family over a test scheme (kept
generic so that the definitional unfolding of `hilbertCohObject` stays cheap). -/
def hilbCohF_iso {T : BigFppfOver B S hS} {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsFinitePresentation B S hS f.hom) (x : HilbertFamilyOver f T) :
    (hilbertCohObject f hf x).F ≅ pushforwardStructureSheaf B S hS
      ((structureSheafQuotSituation f hf).toCoherentSituation.space (hilbertCohObject f hf x).T)
      ⟨x.family.Z, x.family.closed⟩ :=
  hilbertFamilyQuotientIso f hf (CostructuredArrow.mk x.toBase) x.family

/-- The module of the Coh object of a Hilbert family is `i_*𝒪_Z`. -/
def fibreF_iso : (hilbA g hg z).F ≅ pushforwardStructureSheaf B S hS
    ((structureSheafQuotSituation (schemeSpaceMap g) hg).toCoherentSituation.space (hilbA g hg z).T)
    ⟨z.Z, z.closed⟩ :=
  hilbCohF_iso (schemeSpaceMap g) hg ⟨𝟙 _, z⟩

/-- The projection from the fibre `fibreP g hg z t` (a pullback of `g` along the point of the Hilbert scheme corresponding to `t`) to `Ut`. -/
abbrev fibreP_q : fibreP g hg z t ⟶ Ut := pullback.fst g ((hilbA g hg z).pointSchemeHom t)

theorem fibreModule_iso {Uz : BigFppfOver B S hS} (i : Uz ⟶ Ut)
    (hi : IsClosedImmersion ((𝒯).map i)) (hz : IsFamilyOfClosedSubscheme g i z)
    {Zt : Scheme.{u}} (j : Zt ⟶ (𝒯).obj (fibreP g hg z t)) (gt : Zt ⟶ (𝒯).obj Uz)
    (hL : IsPullback gt j ((𝒯).map i) ((𝒯).map (pullback.fst g ((hilbA g hg z).pointSchemeHom t)))) :
    Nonempty ((modulePullback B S hS (fibreE g hg z t).hom).obj ((hilbA g hg z).fibreModule t) ≅
      (assocModule (fibreP g hg z t)).obj ((Scheme.Modules.pushforward j).obj
        (SheafOfModules.unit Zt.ringCatSheaf))) := by
  haveI := hi
  haveI : IsAffineHom ((𝒯).map i) := inferInstance
  have hZc : IsClosedSubspace B S hS
      (Subfunctor.range (yoneda.map i ≫ (fibreBeta g hg z).hom.hom)) := by
    have := z.closed
    rw [hz.Z_eq] at this
    exact this
  have hZd' : (⟨z.Z, z.closed⟩ : ClosedSubspaces B S hS
      ((structureSheafQuotSituation (schemeSpaceMap g) hg).toCoherentSituation.space
        (hilbA g hg z).T).1) = ⟨Subfunctor.range (yoneda.map i ≫ (fibreBeta g hg z).hom.hom), hZc⟩ :=
    Subtype.ext hz.Z_eq
  have key := pullbackFibreModuleIso (fibreP_q g hg z t) i j gt hL.flip (fibreBeta g hg z)
    (fibreE g hg z t).hom
    ((structureSheafQuotSituation (schemeSpaceMap g) hg).toCoherentSituation.relativeMap
      ((hilbA g hg z).pointTestHom t)) (fibreE_hom_relativeMap g hg z t) hZc
  rw [← hZd'] at key
  exact ⟨(modulePullback B S hS (fibreE g hg z t).hom).mapIso
    ((modulePullback B S hS _).mapIso (fibreF_iso g hg z)) ≪≫ key⟩

theorem fibreE_hom_baseChangeProjection :
    (fibreE g hg z t).hom ≫ Space.baseChangeProjection
      (structureSheafQuotSituation (schemeSpaceMap g) hg).toCoherentSituation.f
      ((hilbA g hg z).pointTest t) = schemeSpaceMap (fibreP_q g hg z t) :=
  (IsPullback.isoIsPullback_hom_fst _ _ _ _).trans (Category.comp_id _)

theorem fibreInvertible_iso (H : ((𝒯).obj Ut).Modules)
    [SheafOfModules.IsInvertible ((𝒯).obj Ut).presheaf ((𝒯).obj Ut).ringCatSheaf.2 H] :
    Nonempty ((assocModule (fibreP g hg z t)).obj
        ((Scheme.Modules.pullback ((𝒯).map (fibreP_q g hg z t))).obj H) ≅
      (modulePullback B S hS (fibreE g hg z t).hom).obj
        (fibreInvertible (hilbA g hg z) t (spaceModuleOf H))) := by
  refine ⟨(pullbackAssocIso (fibreP_q g hg z t) H).symm ≪≫ ?_⟩
  exact (eqToIso (congrArg (fun k => (modulePullback B S hS k).obj (spaceModuleOf H))
    (fibreE_hom_baseChangeProjection g hg z t)).symm ≪≫
    ((modulePullbackCompIso B S hS (fibreE g hg z t).hom _).app (spaceModuleOf H)).symm)

end Geom

end KLOS.Descent.Lnt.G3

end
