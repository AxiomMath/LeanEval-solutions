module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L2Pt
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.WeilEss
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L2Univ
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.FieldAJBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.DegreeConstancy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJPointed
public import StacksFrontier.AlgebraicGeometry.Picard.Jacobian.DegreeBaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Restrict

set_option maxSynthPendingDepth 3

/-!
# Base change of Abel–Jacobi data along a field extension, and uniqueness for pointed curves
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.SheafOfModules
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Neron.Spec.R2.L2.Gen

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg restrictPts_left restrictPts_map)
open KLOS.Neron.Spec.Pointed (qxP)

/-- Base change of an abelian variety along a field extension is an abelian variety. -/
theorem isAbelianVariety_restrict {K K' : Type u} [Field K] [Field K'] [Algebra K K']
    (J : Over (Spec (CommRingCat.of K))) [GrpObj J] [IsAbelianVariety K J] :
    IsAbelianVariety K' (restrictGrpObj K' J) := by
  have hgi : GeometricallyIntegral (restrictGrpObj K' J).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd J.hom (specAlg K K')))
  have h1 : IsProper (restrictGrpObj K' J).hom :=
    inferInstanceAs (IsProper (pullback.snd J.hom (specAlg K K')))
  have h2 : IsSeparated (restrictGrpObj K' J).hom :=
    inferInstanceAs (IsSeparated (pullback.snd J.hom (specAlg K K')))
  have h3 : LocallyOfFiniteType (restrictGrpObj K' J).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd J.hom (specAlg K K')))
  have h4 : QuasiCompact (restrictGrpObj K' J).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd J.hom (specAlg K K')))
  have hint : IsIntegral (restrictGrpObj K' J).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (restrictGrpObj K' J).hom
  exact @IsAbelianVariety.mk K' _ (restrictGrpObj K' J) _
    (@IsProperVariety.mk K' _ _ _
      (@IsVariety.mk K' _ _ _ hint _ _ _) _) hgi

section BC

variable {F : Type u} [Field F] {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of F))
  (K : Type u) [Field K] [Algebra F K] {L : Type u} [Field L] (φ : K →+* L)

/-- `(C_K)_L ≅ C_L`. -/
def eK : extCurve (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ ≅
    extCurve f (φ.comp (algebraMap F K)) :=
  (pullbackLeftPullbackSndIso f (Spec.map (CommRingCat.ofHom (algebraMap F K)))
    (Spec.map (CommRingCat.ofHom φ))).trans
    (pullback.congrHom rfl (by rw [← Spec.map_comp]; rfl))


theorem eK_hom_fst : (eK f K φ).hom ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (φ.comp (algebraMap F K)))) =
    pullback.fst _ _ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap F K))) := by
  unfold eK
  erw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]
  exact pullbackLeftPullbackSndIso_hom_fst f (Spec.map (CommRingCat.ofHom (algebraMap F K))) (Spec.map (CommRingCat.ofHom φ))

theorem eK_hom_snd : (eK f K φ).hom ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (φ.comp (algebraMap F K)))) =
    pullback.snd _ _ := by
  unfold eK
  erw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]
  exact pullbackLeftPullbackSndIso_hom_snd f (Spec.map (CommRingCat.ofHom (algebraMap F K))) (Spec.map (CommRingCat.ofHom φ))


theorem eK_comp_snd : (eK f K φ).inv ≫ extCurveπ (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ =
    extCurveπ f (φ.comp (algebraMap F K)) := by
  rw [Iso.inv_comp_eq]; exact (eK_hom_snd f K φ).symm

/-- Pullback of degree-zero classes from `(C_K)_L` to `C_L`, as an isomorphism of groups. -/
def eKPic : Multiplicative (picDegZero (extCurveπ (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ)) ≃*
    Multiplicative (picDegZero (extCurveπ f (φ.comp (algebraMap F K)))) :=
  picDegZeroEquiv (eK f K φ).symm _ _ (eK_comp_snd f K φ)

variable {f K} in
theorem eKPic_val (y : Multiplicative (picDegZero (extCurveπ (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ))) :
    ((eKPic f K φ y).toAdd : picDegZero (extCurveπ f (φ.comp (algebraMap F K)))).1 =
      pullbackPicardHom (eK f K φ).inv (y.toAdd : picDegZero _).1 := rfl

variable {f K} in
/-- The Abel–Jacobi map of the base change `baseChangeAJ`. -/
def baseChangeAJ_aj (G : CurveAJ f) (hK : EssFT (algebraMap F K)) {L : Type u} [Field L]
    (φ : K →+* L) (hφ : EssFT φ) :
    Multiplicative (picDegZero (extCurveπ (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ)) →* PtsAt (restrictGrpObj K G.J) φ :=
  ((restrictPts G.J φ).symm.toMonoidHom.comp
      (G.aj (φ.comp (algebraMap F K)) (essFT_comp _ _ hK hφ))).comp (eKPic f K φ).toMonoidHom

variable {f K} in
theorem baseChangeAJ_aj_injective (G : CurveAJ f) (hK : EssFT (algebraMap F K)) {L : Type u}
    [Field L] (φ : K →+* L) (hφ : EssFT φ) : Function.Injective (baseChangeAJ_aj G hK φ hφ) :=
  ((restrictPts G.J φ).symm.injective.comp
      (G.aj_injective (φ.comp (algebraMap F K)) (essFT_comp _ _ hK hφ))).comp
      (eKPic f K φ).injective

variable {f K} in
theorem baseChangeAJ_aj_surjective (G : CurveAJ f) (hK : EssFT (algebraMap F K)) {L : Type u}
    [Field L] (φ : K →+* L) (hφ : EssFT φ)
    (hpt : ∃ σ : Spec (CommRingCat.of L) ⟶ extCurve (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ,
      σ ≫ extCurveπ (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ = 𝟙 _) :
    Function.Surjective (baseChangeAJ_aj G hK φ hφ) := fun y => by
    obtain ⟨σ, hσ⟩ := hpt
    obtain ⟨z, hz⟩ := G.aj_surjective (φ.comp (algebraMap F K)) (essFT_comp _ _ hK hφ)
      ⟨σ ≫ (eK f K φ).hom, by
        rw [Category.assoc, eK_hom_snd]; exact hσ⟩ (restrictPts G.J φ y)
    refine ⟨(eKPic f K φ).symm z, ?_⟩
    show (restrictPts G.J φ).symm (G.aj _ _ ((eKPic f K φ) ((eKPic f K φ).symm z))) = y
    rw [MulEquiv.apply_symm_apply, hz, MulEquiv.symm_apply_apply]

variable {f K} in
/-- Naturality of `eKPic` with respect to a morphism `g` of curves over `ρ'`. -/
theorem eKPic_natural {L L' : Type u} [Field L] [Field L'] (φ : K →+* L) (φ' : K →+* L')
    (g : extCurve (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ' ⟶
      extCurve (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ)
    (x : picDegZero (extCurveπ (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ))
    (x' : picDegZero (extCurveπ (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ'))
    (hx : pullbackPicardHom g (x : (extCurve (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ).picardGroup) =
      (x' : (extCurve (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ').picardGroup)) :
    pullbackPicardHom ((eK f K φ').inv ≫ g ≫ (eK f K φ).hom)
        ((eKPic f K φ (Multiplicative.ofAdd x) : Multiplicative _).toAdd : picDegZero _) =
        ((eKPic f K φ' (Multiplicative.ofAdd x')).toAdd : picDegZero _) := by
  show pullbackPicardHom ((eK f K φ').inv ≫ g ≫ (eK f K φ).hom) (pullbackPicardHom (eK f K φ).inv x.1) =
    pullbackPicardHom (eK f K φ').inv x'.1
  rw [← hx, ← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply]
  congr 1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {f K} in
theorem baseChangeAJ_aj_natural (G : CurveAJ f) (hK : EssFT (algebraMap F K)) {L L' : Type u}
    [Field L] [Field L'] (φ : K →+* L) (hφ : EssFT φ) (ρ' : L →+* L') (φ' : K →+* L')
    (hφ' : EssFT φ') (h : ρ'.comp φ = φ')
    (g : extCurve (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ' ⟶
      extCurve (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ)
    (hg1 : g ≫ extCurveπ (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ =
      extCurveπ (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ' ≫
        Spec.map (CommRingCat.ofHom ρ'))
    (hg2 : g ≫ extCurveι (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ =
      extCurveι (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ')
    (x : picDegZero (extCurveπ (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ))
    (x' : picDegZero (extCurveπ (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ'))
    (hx : pullbackPicardHom g (x : (extCurve (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ).picardGroup) =
      (x' : (extCurve (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))) φ').picardGroup)) :
    baseChangeAJ_aj G hK φ' hφ' (Multiplicative.ofAdd x') =
      PtsAt.map (restrictGrpObj K G.J) ρ' h
        (baseChangeAJ_aj G hK φ hφ (Multiplicative.ofAdd x)) := by
    have h' : ρ'.comp (φ.comp (algebraMap F K)) = φ'.comp (algebraMap F K) := by
      rw [← RingHom.comp_assoc, h]
    let gt : extCurve f (φ'.comp (algebraMap F K)) ⟶ extCurve f (φ.comp (algebraMap F K)) :=
      (eK f K φ').inv ≫ g ≫ (eK f K φ).hom
    have ha : gt ≫ extCurveπ f (φ.comp (algebraMap F K)) =
        extCurveπ f (φ'.comp (algebraMap F K)) ≫ Spec.map (CommRingCat.ofHom ρ') := by
      have e1 := eK_hom_snd f K φ
      have e2 := eK_comp_snd f K φ'
      simp only [gt, Category.assoc, e1]
      rw [hg1, ← Category.assoc, e2]
    have hb : gt ≫ extCurveι f (φ.comp (algebraMap F K)) =
        extCurveι f (φ'.comp (algebraMap F K)) := by
      have e1 := eK_hom_fst f K φ
      have e2 := eK_hom_fst f K φ'
      simp only [gt, Category.assoc, e1]
      rw [← Category.assoc g, hg2, ← e2, Iso.inv_hom_id_assoc]
    have hc := eKPic_natural (f := f) (K := K) φ φ' g x x' hx
    have := G.aj_natural (φ.comp (algebraMap F K)) (essFT_comp _ _ hK hφ) ρ'
      (φ'.comp (algebraMap F K)) (essFT_comp _ _ hK hφ') h' gt ha hb _ _ hc
    show (restrictPts G.J φ').symm (G.aj _ _ (eKPic f K φ' (Multiplicative.ofAdd x'))) =
      PtsAt.map (restrictGrpObj K G.J) ρ' h ((restrictPts G.J φ).symm
        (G.aj _ _ (eKPic f K φ (Multiplicative.ofAdd x))))
    apply (restrictPts G.J φ').injective
    rw [MulEquiv.apply_symm_apply, restrictPts_map, MulEquiv.apply_symm_apply]
    exact this

variable {f K} in
/-- **Base change of Abel–Jacobi data** along an essentially finite type field extension `K/F`. -/
def baseChangeAJ (G : CurveAJ f) (hK : EssFT (algebraMap F K)) :
    CurveAJ (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F K)))) where
  J := restrictGrpObj K G.J
  grp := inferInstance
  comm := by
    haveI := isAbelianVariety_restrict (K' := K) G.J
    exact isCommMonObj_of_isProper_of_geometricallyIntegral _
  abelian := isAbelianVariety_restrict (K' := K) G.J
  aj := fun {L} _ φ hφ => baseChangeAJ_aj G hK φ hφ
  aj_injective := fun {L} _ φ hφ => baseChangeAJ_aj_injective G hK φ hφ
  aj_surjective := fun {L} _ φ hφ hpt => baseChangeAJ_aj_surjective G hK φ hφ hpt
  aj_natural := fun {L L'} _ _ φ hφ ρ' φ' hφ' h g hg1 hg2 x x' hx =>
    baseChangeAJ_aj_natural G hK φ hφ ρ' φ' hφ' h g hg1 hg2 x x' hx

end BC


section DegZero

variable {F : Type u} [Field F] {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of F))

theorem isPullback_ext {L M : Type u} [Field L] [Field M] (φ : F →+* L) (φ' : F →+* M)
    (ρ' : L →+* M) (h : ρ'.comp φ = φ') (g : extCurve f φ' ⟶ extCurve f φ)
    (hg1 : g ≫ extCurveπ f φ = extCurveπ f φ' ≫ Spec.map (CommRingCat.ofHom ρ'))
    (hg2 : g ≫ extCurveι f φ = extCurveι f φ') :
    IsPullback g (extCurveπ f φ') (extCurveπ f φ) (Spec.map (CommRingCat.ofHom ρ')) := by
  refine IsPullback.of_right (h₁₂ := extCurveι f φ) (v₁₃ := f)
    (h₂₂ := Spec.map (CommRingCat.ofHom φ)) ?_ hg1 (IsPullback.of_hasPullback _ _)
  rw [hg2]
  have e2 : Spec.map (CommRingCat.ofHom ρ') ≫ Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom φ') := by
    rw [← Spec.map_comp, ← h]; rfl
  rw [e2]
  exact IsPullback.of_hasPullback _ _

/-- Pullback along a field extension preserves degree zero on a smooth proper curve. -/
theorem pullback_mem_picDegZero_ext [SmoothOfRelativeDimension 1 f] [IsProper f]
    {L M : Type u} [Field L] [Field M] (φ : F →+* L) (φ' : F →+* M)
    (ρ' : L →+* M) (h : ρ'.comp φ = φ') (g : extCurve f φ' ⟶ extCurve f φ)
    (hg1 : g ≫ extCurveπ f φ = extCurveπ f φ' ≫ Spec.map (CommRingCat.ofHom ρ'))
    (hg2 : g ≫ extCurveι f φ = extCurveι f φ') (x : (extCurve f φ).picardGroup)
    (hx : x ∈ picDegZero (extCurveπ f φ)) :
    pullbackPicardHom g x ∈ picDegZero (extCurveπ f φ') := by
  haveI hp : IsProper (extCurveπ f φ) := inferInstanceAs (IsProper (pullback.snd _ _))
  haveI hp' : IsProper (extCurveπ f φ') := inferInstanceAs (IsProper (pullback.snd _ _))
  haveI hsm := DegConst.smoothOfRelativeDimension_snd f (Spec.map (CommRingCat.ofHom φ))
  haveI hsm' := DegConst.smoothOfRelativeDimension_snd f (Spec.map (CommRingCat.ofHom φ'))
  have hd : topologicalKrullDim (extCurve f φ) ≤ 1 :=
    @DegConst.topologicalKrullDim_le_one_of_smooth _ _ _ (pullback.snd f _) hsm
  have hd' : topologicalKrullDim (extCurve f φ') ≤ 1 :=
    @DegConst.topologicalKrullDim_le_one_of_smooth _ _ _ (pullback.snd f _) hsm'
  letI : Algebra L M := ρ'.toAlgebra
  have hP := isPullback_ext f φ φ' ρ' h g hg1 hg2
  have e := Stacks.Picard.ofSchemeDegree_schemePullbackClass_of_isPullback L M _ _ _ hP hd hd' x
  rw [picDegZero] at hx ⊢
  simp only [AddSubgroup.mem_iInf] at hx ⊢
  intro hp'' hd''
  rw [AddMonoidHom.mem_ker, DegConst.pullbackPicardHom_eq_schemePullbackClass]
  have := hx hp hd
  rw [AddMonoidHom.mem_ker] at this
  exact e.trans this

end DegZero


section Unique

variable {F : Type u} [Field F] {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of F))
  [SmoothOfRelativeDimension 1 f] [IsProper f]
  (τ : Spec (CommRingCat.of F) ⟶ C) (hτ : τ ≫ f = 𝟙 _)

include hτ in
theorem exists_section_ext {L : Type u} [Field L] (φ : F →+* L) :
    ∃ σ : Spec (CommRingCat.of L) ⟶ extCurve f φ, σ ≫ extCurveπ f φ = 𝟙 _ :=
  ⟨pullback.lift (Spec.map (CommRingCat.ofHom φ) ≫ τ) (𝟙 _) (by
    rw [Category.assoc, hτ, Category.comp_id, Category.id_comp]), pullback.lift_snd _ _ _⟩

/-- The canonical map `C_L' ⟶ C_L` for `ρ' : L → L'` over `F`. -/
def extMap {L M : Type u} [Field L] [Field M] (φ : F →+* L) (φ' : F →+* M) (ρ' : L →+* M)
    (h : ρ'.comp φ = φ') : extCurve f φ' ⟶ extCurve f φ :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ρ')) (by
    rw [Category.assoc, ← Spec.map_comp, pullback.condition]
    congr 2
    rw [← h]; rfl)

theorem extMap_π {L M : Type u} [Field L] [Field M] (φ : F →+* L) (φ' : F →+* M) (ρ' : L →+* M)
    (h : ρ'.comp φ = φ') : extMap f φ φ' ρ' h ≫ extCurveπ f φ =
    extCurveπ f φ' ≫ Spec.map (CommRingCat.ofHom ρ') := pullback.lift_snd _ _ _

theorem extMap_ι {L M : Type u} [Field L] [Field M] (φ : F →+* L) (φ' : F →+* M) (ρ' : L →+* M)
    (h : ρ'.comp φ = φ') : extMap f φ φ' ρ' h ≫ extCurveι f φ = extCurveι f φ' :=
  pullback.lift_fst _ _ _

include hτ in
/-- **Uniqueness of the Jacobian of a pointed curve**: two Abel–Jacobi data `G₁`, `G₂` for a
pointed curve are isomorphic by an isomorphism of group schemes compatible with `aj`. -/
theorem exists_iso_of_pointed (G₁ G₂ : CurveAJ f) :
    ∃ Θ : G₁.J ≅ G₂.J, IsMonHom Θ.hom ∧ ∀ {L : Type u} [Field L] (φ : F →+* L) (hφ : EssFT φ)
      (y : Multiplicative (picDegZero (extCurveπ f φ))), G₂.aj φ hφ y = G₁.aj φ hφ y ≫ Θ.hom := by
  let e₁ : ∀ {L : Type u} [Field L] (φ : F →+* L) (hφ : EssFT φ),
      Multiplicative (picDegZero (extCurveπ f φ)) ≃* PtsAt G₁.J φ :=
    fun φ hφ => MulEquiv.ofBijective (G₁.aj φ hφ)
      ⟨G₁.aj_injective φ hφ, G₁.aj_surjective φ hφ (exists_section_ext f τ hτ φ)⟩
  let e₂ : ∀ {L : Type u} [Field L] (φ : F →+* L) (hφ : EssFT φ),
      Multiplicative (picDegZero (extCurveπ f φ)) ≃* PtsAt G₂.J φ :=
    fun φ hφ => MulEquiv.ofBijective (G₂.aj φ hφ)
      ⟨G₂.aj_injective φ hφ, G₂.aj_surjective φ hφ (exists_section_ext f τ hτ φ)⟩
  let θ : ∀ {L : Type u} [Field L] (φ : F →+* L), EssFT φ → (PtsAt G₁.J φ ≃* PtsAt G₂.J φ) :=
    fun φ hφ => (e₁ φ hφ).symm.trans (e₂ φ hφ)
  have hθ : ∀ {L L' : Type u} [Field L] [Field L'] (ρ' : L →+* L') (φ : F →+* L)
      (φ' : F →+* L') (h : ρ'.comp φ = φ') (hφ : EssFT φ) (hφ' : EssFT φ') (w : PtsAt G₁.J φ),
      θ φ' hφ' (PtsAt.map G₁.J ρ' h w) = PtsAt.map G₂.J ρ' h (θ φ hφ w) := by
    intro L L' _ _ ρ' φ φ' h hφ hφ' w
    obtain ⟨x, rfl⟩ := (e₁ φ hφ).surjective w
    have hx' : pullbackPicardHom (extMap f φ φ' ρ' h) (Multiplicative.toAdd x : picDegZero _).1 ∈
        picDegZero (extCurveπ f φ') :=
      pullback_mem_picDegZero_ext f φ φ' ρ' h _ (extMap_π f φ φ' ρ' h) (extMap_ι f φ φ' ρ' h) _
        (Multiplicative.toAdd x).2
    let x' : Multiplicative (picDegZero (extCurveπ f φ')) :=
      Multiplicative.ofAdd ⟨_, hx'⟩
    have n1 := G₁.aj_natural φ hφ ρ' φ' hφ' h (extMap f φ φ' ρ' h) (extMap_π f φ φ' ρ' h)
      (extMap_ι f φ φ' ρ' h) (Multiplicative.toAdd x) ⟨_, hx'⟩ rfl
    have n2 := G₂.aj_natural φ hφ ρ' φ' hφ' h (extMap f φ φ' ρ' h) (extMap_π f φ φ' ρ' h)
      (extMap_ι f φ φ' ρ' h) (Multiplicative.toAdd x) ⟨_, hx'⟩ rfl
    simp only [ofAdd_toAdd] at n1 n2
    have h1 : PtsAt.map G₁.J ρ' h (e₁ φ hφ x) = e₁ φ' hφ' x' := n1.symm
    have h2 : e₂ φ' hφ' x' = PtsAt.map G₂.J ρ' h (e₂ φ hφ x) := n2
    show (e₂ φ' hφ') ((e₁ φ' hφ').symm (PtsAt.map G₁.J ρ' h (e₁ φ hφ x))) =
      PtsAt.map G₂.J ρ' h ((e₂ φ hφ) ((e₁ φ hφ).symm (e₁ φ hφ x)))
    rw [h1, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    exact h2
  obtain ⟨Θ, hΘ, hW⟩ := weil_iso_of_pts_ess G₁.J G₂.J θ hθ
  refine ⟨Θ, hΘ, fun {L} _ φ hφ y => ?_⟩
  have := hW φ hφ (G₁.aj φ hφ y)
  have e : θ φ hφ (G₁.aj φ hφ y) = G₂.aj φ hφ y := by
    show (e₂ φ hφ) ((e₁ φ hφ).symm ((e₁ φ hφ) y)) = _
    rw [MulEquiv.symm_apply_apply]; rfl
  rw [← e]; exact this

end Unique


section Hyps

variable {F : Type u} [Field F] {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of F))

/-- The hypotheses on a curve are stable under base change of the base field. -/
theorem base_change_curve_hyps (h1 : SmoothOfRelativeDimension 1 f) (h2 : IsProjectiveMorphism f)
    (h3 : KLOS.Neron.GeomConnectedFibres f) {K : Type u} [Field K]
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of F)) :
    SmoothOfRelativeDimension 1 (pullback.snd f y) ∧ IsProjectiveMorphism (pullback.snd f y) ∧
      KLOS.Neron.GeomConnectedFibres (pullback.snd f y) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback f y) h1
  · exact h2.baseChange _
  · intro L _ z
    haveI : ConnectedSpace ((pullback f (z ≫ y) : Scheme.{u}) : Type u) := h3 L _
    let e := Scheme.homeoOfIso (pullbackLeftPullbackSndIso f y z)
    exact (Homeomorph.surjective e.symm).connectedSpace e.symm.continuous

end Hyps


section Universal2

variable {F : Type u} [Field F] {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of F))
  {R : Type u} [CommRing R] (ρ : F →+* R)
  {W : Scheme.{u}} (wR : W ⟶ Spec (CommRingCat.of R))

variable {f} in
/-- Comparison of the two descriptions of the restriction map to the fibre `C_L` of the base
change of `f` to `R₁`. -/
theorem qx_eq_eK_inv_qxP {R₁ : Type u} [Field R₁] [Algebra F R₁] {W₁ : Scheme.{u}}
    (w₁ : W₁ ⟶ Spec (CommRingCat.of R₁)) {L : Type u} [Field L] (β : R₁ →+* L)
    (x : Spec (CommRingCat.of L) ⟶ W₁) (hx : x ≫ w₁ = Spec.map (CommRingCat.ofHom β)) :
    qx f (algebraMap F R₁) β w₁ x hx = (eK f R₁ β).inv ≫
      qxP (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F R₁)))) w₁ β x hx := by
  let fK := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F R₁)))
  have a1 := eK_hom_fst f R₁ β
  have a2 := eK_comp_snd f R₁ β
  have a3 : pullback.fst fK (Spec.map (CommRingCat.ofHom β)) ≫ fK =
      pullback.snd fK (Spec.map (CommRingCat.ofHom β)) ≫ Spec.map (CommRingCat.ofHom β) :=
    pullback.condition
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · have hQ1 : qxP fK w₁ β x hx ≫ pullback.fst fK w₁ = pullback.fst _ _ :=
        pullback.lift_fst _ _ _
      rw [Category.assoc, qx_fst_fst]
      simp only [Category.assoc]
      rw [reassoc_of% hQ1, ← a1, Iso.inv_hom_id_assoc]
    · have hQ1 : qxP fK w₁ β x hx ≫ pullback.fst fK w₁ = pullback.fst _ _ :=
        pullback.lift_fst _ _ _
      rw [Category.assoc, qx_fst_snd]
      simp only [Category.assoc]
      rw [reassoc_of% hQ1, a3, ← Category.assoc, a2]
  · have hQ2 : qxP fK w₁ β x hx ≫ pullback.snd fK w₁ = pullback.snd _ _ ≫ x :=
      pullback.lift_snd _ _ _
    rw [qx_snd]
    simp only [Category.assoc]
    rw [hQ2, ← Category.assoc, a2]

/-- **The universal line bundle.**  `f : C → Spec F` a smooth projective geometrically
connected curve, `G` its Jacobian data, `R` an essentially finite type field extension of `F` over which `C` has a
point `τ`.  For every `R`-scheme `W` of finite type and every `F`-morphism `m : W → G.J`, there is
a line bundle `N` on `C_R ×_R W` whose restriction `qx^*N` to the fibre `C_L` over every field point
`x : Spec L → W` (`L` ess. f.t. over `F`) has degree `0` and Abel–Jacobi class `x ≫ m`.

Proof: over `R` the base change of `G` and the pointed Jacobian with its universal bundle
(`exists_curveAJ_univ_of_point`) are two Abel–Jacobi data of the pointed curve `C_R`, hence
isomorphic by Weil's theorem (`exists_iso_of_pointed`); transport `m` and use the universal bundle. -/
theorem exists_universal (h1 : SmoothOfRelativeDimension 1 f) (h2 : IsProjectiveMorphism f)
    (h3 : KLOS.Neron.GeomConnectedFibres f) (G : CurveAJ f)
    (hfe : IsField R ∧ EssFT ρ)
    (τ : Spec (CommRingCat.of R) ⟶ C) (hτ : τ ≫ f = Spec.map (CommRingCat.ofHom ρ))
    [LocallyOfFiniteType wR] [QuasiCompact wR]
    (m : W ⟶ G.J.left) (hm : m ≫ G.J.hom = wR ≫ Spec.map (CommRingCat.ofHom ρ)) :
    ∃ N : (pullback (pullback.snd f (Spec.map (CommRingCat.ofHom ρ))) wR).picardGroup,
      ∀ {L : Type u} [Field L] (β : R →+* L) (hβ : EssFT (β.comp ρ))
        (x : Spec (CommRingCat.of L) ⟶ W) (hx : x ≫ wR = Spec.map (CommRingCat.ofHom β)),
        ∃ hmem : pullbackPicardHom (qx f ρ β wR x hx) N ∈ picDegZero (extCurveπ f (β.comp ρ)),
          G.aj (β.comp ρ) hβ (Multiplicative.ofAdd ⟨_, hmem⟩) = ptOf ρ β wR m hm x hx := by
  obtain ⟨hF, hρE'⟩ := hfe
  letI : Field R := hF.toField
  letI : Algebra F R := ρ.toAlgebra
  have hρE : EssFT (algebraMap F R) := hρE'
  have kk := base_change_curve_hyps f h1 h2 h3 (Spec.map (CommRingCat.ofHom ρ))
  have k1 := kk.1
  have k2 := kk.2.1
  have k3 := kk.2.2
  haveI := k1
  haveI : IsProper f := isProper_of_isProjectiveMorphism f h2
  let fK := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap F R)))
  let τK : Spec (CommRingCat.of R) ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap F R))) :=
    pullback.lift τ (𝟙 _) (by rw [hτ, Category.id_comp])
  have hτK : τK ≫ fK = 𝟙 _ := pullback.lift_snd _ _ _
  let G'' : CurveAJ fK := baseChangeAJ G hρE
  obtain ⟨G', hG'⟩ := exists_curveAJ_univ_of_point fK k1 k2 k3 τK hτK
  obtain ⟨Θ, hΘ, hΘaj⟩ := exists_iso_of_pointed fK τK hτK G'' G'
  let m'' : W ⟶ (restrictGrpObj R G.J).left :=
    pullback.lift m wR (by rw [hm]; rfl)
  have hm''1 : m'' ≫ pullback.fst G.J.hom (specAlg F R) = m := pullback.lift_fst _ _ _
  have hm''2 : m'' ≫ (restrictGrpObj R G.J).hom = wR := pullback.lift_snd _ _ _
  let mu : W ⟶ G'.J.left := m'' ≫ Θ.hom.left
  have hmu : mu ≫ G'.J.hom = wR := by
    have := Over.w Θ.hom
    exact (Category.assoc _ _ _).trans ((congrArg (fun t => m'' ≫ t) this).trans hm''2)
  obtain ⟨N, hN⟩ := hG' wR mu hmu
  refine ⟨N, ?_⟩
  intro L _ β hβ x hx
  have hβ' : EssFT β := by
    letI : Algebra R L := β.toAlgebra
    letI : Algebra F L := (β.comp ρ).toAlgebra
    haveI : IsScalarTower F R L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : Algebra.EssFiniteType F L := hβ
    haveI : Algebra.EssFiniteType F R := hρE
    exact Algebra.EssFiniteType.of_comp F R L
  obtain ⟨hmem', hAJ⟩ := hN β hβ' x hx
  have hq : qx f ρ β wR x hx = (eK f R β).inv ≫ qxP fK wR β x hx :=
    qx_eq_eK_inv_qxP (f := f) (w₁ := wR) β x hx
  let y : Multiplicative (picDegZero (extCurveπ fK β)) := Multiplicative.ofAdd ⟨_, hmem'⟩
  let z := eKPic f R β y
  have hz : (Multiplicative.toAdd z).1 =
      pullbackPicardHom (qx f ρ β wR x hx) N :=
    (eKPic_val (f := f) (K := R) (φ := β) y).trans
      ((pullbackPicardHom_comp_apply (eK f R β).inv (qxP fK wR β x hx) N).symm.trans
        (congrArg (fun t => pullbackPicardHom t N) hq.symm))
  have hmem : pullbackPicardHom (qx f ρ β wR x hx) N ∈ picDegZero (extCurveπ f (β.comp ρ)) := by
    rw [← hz]; exact (Multiplicative.toAdd z).2
  have hzz : (Multiplicative.ofAdd ⟨_, hmem⟩ : Multiplicative (picDegZero (extCurveπ f (β.comp ρ)))) = z :=
    congrArg Multiplicative.ofAdd (Subtype.ext hz.symm)
  refine ⟨hmem, ?_⟩
  rw [hzz]
  have hA := hAJ.symm.trans (hΘaj β hβ' y)
  have hG'' : G''.aj β hβ' y = Over.homMk (x ≫ m'') ((Category.assoc _ _ _).trans
      ((congrArg (fun t => x ≫ t) hm''2).trans hx)) := by
    apply Over.OverMorphism.ext
    haveI : IsIso Θ.hom.left := (Over.forget _).map_isIso Θ.hom
    rw [← cancel_mono Θ.hom.left]
    have := congrArg Over.Hom.left hA
    simp only [Over.homMk_left, Over.comp_left, mu, Category.assoc] at this ⊢
    exact this.symm
  show G.aj (β.comp ρ) hβ z = _
  have hres : (restrictPts G.J β) (G''.aj β hβ' y) = G.aj (β.comp (algebraMap F R)) hβ z :=
    (restrictPts G.J β).apply_symm_apply (G.aj (β.comp (algebraMap F R)) hβ z)
  refine hres.symm.trans ?_
  rw [hG'']
  apply Over.OverMorphism.ext
  refine (restrictPts_left G.J (R₂ := R) (ψ := β) _).trans ?_
  simp only [Over.homMk_left, ptOf, Category.assoc, hm''1]
  exact (Category.assoc _ _ _).trans (congrArg (fun t => x ≫ t) hm''1)

end Universal2

end KLOS.Neron.Spec.R2.L2.Gen

end
