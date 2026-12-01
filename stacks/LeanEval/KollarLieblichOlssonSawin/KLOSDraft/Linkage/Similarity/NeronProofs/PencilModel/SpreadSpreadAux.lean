module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import StacksFrontier.AlgebraicGeometry.Limits.RelationModel
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.ClosedImmersion
public import StacksFrontier.AlgebraicGeometry.AffineStageDescent.Basic
import StacksFrontier.AlgebraicGeometry.Quot.C1746Private.NoetherianApproximation.ProjectiveImmersionStageModel
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `exists_spread`: descent of projective morphisms along a limit
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

/-! ### Closed immersions into projective space descend -/

private theorem isPullback_psOverMap (n : ℕ) {S' S : Scheme.{u}} (g : S' ⟶ S) :
    IsPullback (projectiveSpaceOverMap n g) (projectiveSpaceOver n S' ↘ S')
      (projectiveSpaceOver n S ↘ S) g :=
  isPullback_projectiveSpaceOverMap n g

/-- The base change of `ji : X_i ⟶ ℙⁿ_S` over `S` along `p : T ⟶ S` is a closed immersion if and
only if the corresponding model `jt : X_t ⟶ ℙⁿ_T` of its base change is. -/
private theorem isClosedImmersion_overPullback_map_iff (n : ℕ) {S Xi : Scheme.{u}} (fi : Xi ⟶ S)
    (ji : Xi ⟶ projectiveSpaceOver n S) (hji : ji ≫ (projectiveSpaceOver n S ↘ S) = fi)
    {T Xt : Scheme.{u}} (p : T ⟶ S) (ft : Xt ⟶ T) (gt : Xt ⟶ Xi)
    (jt : Xt ⟶ projectiveSpaceOver n T) (hpb : IsPullback gt ft fi p)
    (hjt : jt ≫ (projectiveSpaceOver n T ↘ T) = ft)
    (hgj : gt ≫ ji = jt ≫ projectiveSpaceOverMap n p) :
    IsClosedImmersion ((Over.pullback p).map
      (Over.homMk ji hji : Over.mk fi ⟶ Over.mk (projectiveSpaceOver n S ↘ S))).left ↔
      IsClosedImmersion jt := by
  have hP := isPullback_psOverMap n p
  let ψ : pullback fi p ⟶ pullback (projectiveSpaceOver n S ↘ S) p :=
    ((Over.pullback p).map
      (Over.homMk ji hji : Over.mk fi ⟶ Over.mk (projectiveSpaceOver n S ↘ S))).left
  have h₁ : ψ ≫ pullback.fst (projectiveSpaceOver n S ↘ S) p = pullback.fst fi p ≫ ji :=
    overPullback_map_left_fst _ _
  have h₂ : ψ ≫ pullback.snd (projectiveSpaceOver n S ↘ S) p = pullback.snd fi p :=
    overPullback_map_left_snd _ _
  have he : hpb.isoPullback.hom ≫ ψ = jt ≫ hP.isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, h₁, ← Category.assoc, IsPullback.isoPullback_hom_fst, Category.assoc,
        IsPullback.isoPullback_hom_fst]
      exact hgj
    · rw [Category.assoc, h₂, Category.assoc, IsPullback.isoPullback_hom_snd,
        IsPullback.isoPullback_hom_snd]
      exact hjt.symm
  change IsClosedImmersion ψ ↔ _
  constructor
  · intro h
    have : jt = hpb.isoPullback.hom ≫ ψ ≫ hP.isoPullback.inv := by
      rw [← Category.assoc, he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance
  · intro h
    have : ψ = hpb.isoPullback.inv ≫ jt ≫ hP.isoPullback.hom := by
      rw [← he, Iso.inv_hom_id_assoc]
    rw [this]
    infer_instance

section StageModel

variable {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)] [∀ i, CompactSpace (D.obj i)]
  [∀ i, QuasiSeparatedSpace (D.obj i)]

/-- **A projective morphism of finite presentation to the limit has a projective stage model.** -/
theorem exists_projective_stageModel (hc : IsLimit c) {X : Scheme.{u}} (f : X ⟶ c.pt)
    (hf : FinitePresentation f) (hproj : IsProjectiveMorphism f) :
    ∃ (i : I) (Xi : Scheme.{u}) (fi : Xi ⟶ D.obj i) (g : X ⟶ Xi),
      IsProjectiveMorphism fi ∧ IsPullback g f fi (c.π.app i) := by
  obtain ⟨n, j, hj, hjf⟩ := hproj
  obtain ⟨i, Xi, fi, g, ji, hfi, hpb, hji, hgj⟩ :=
    AlgebraicGeometry.exists_projectiveStageModel D c f n j hjf hc hf
  have : QuasiCompact fi := hfi.2.1
  have : QuasiSeparated fi := hfi.2.2
  have : LocallyOfFinitePresentation fi := hfi.1
  have : CompactSpace Xi := QuasiCompact.compactSpace_of_compactSpace fi
  have : QuasiSeparatedSpace Xi := quasiSeparatedSpace_of_quasiSeparated fi
  have hPfp : FinitePresentation (projectiveSpaceOver n (D.obj i) ↘ D.obj i) :=
    ProjectiveQuot.finitePresentation_projectiveSpaceOver n (D.obj i)
  have : QuasiCompact (projectiveSpaceOver n (D.obj i) ↘ D.obj i) := hPfp.2.1
  have : QuasiSeparated (projectiveSpaceOver n (D.obj i) ↘ D.obj i) := hPfp.2.2
  have : CompactSpace (projectiveSpaceOver n (D.obj i)) :=
    QuasiCompact.compactSpace_of_compactSpace (projectiveSpaceOver n (D.obj i) ↘ D.obj i)
  have : QuasiSeparatedSpace (projectiveSpaceOver n (D.obj i)) :=
    quasiSeparatedSpace_of_quasiSeparated (projectiveSpaceOver n (D.obj i) ↘ D.obj i)
  let X₀ : Over (D.obj i) := Over.mk fi
  let Y₀ : Over (D.obj i) := Over.mk (projectiveSpaceOver n (D.obj i) ↘ D.obj i)
  let f₀ : X₀ ⟶ Y₀ := Over.homMk ji hji
  have : CompactSpace X₀.left := inferInstanceAs (CompactSpace Xi)
  have : QuasiSeparatedSpace X₀.left := inferInstanceAs (QuasiSeparatedSpace Xi)
  have : CompactSpace Y₀.left :=
    inferInstanceAs (CompactSpace (projectiveSpaceOver n (D.obj i)))
  have : QuasiSeparatedSpace Y₀.left :=
    inferInstanceAs (QuasiSeparatedSpace (projectiveSpaceOver n (D.obj i)))
  have : LocallyOfFiniteType f₀.left := by
    have : LocallyOfFiniteType (ji ≫ (projectiveSpaceOver n (D.obj i) ↘ D.obj i)) := by
      rw [hji]; infer_instance
    exact locallyOfFiniteType_of_comp ji (projectiveSpaceOver n (D.obj i) ↘ D.obj i)
  have hlim : IsClosedImmersion ((Over.pullback (c.π.app i)).map f₀).left :=
    (isClosedImmersion_overPullback_map_iff n fi ji hji (c.π.app i) f g j hpb hjf hgj).2 hj
  obtain ⟨k, hk, hk'⟩ := exists_isClosedImmersion_baseChange_of_isLimit D c hc i X₀ Y₀ f₀
  have hw : (f ≫ c.π.app k) ≫ D.map hk = g ≫ fi := by
    rw [Category.assoc, c.w hk, hpb.w]
  let g' : X ⟶ pullback (D.map hk) fi := pullback.lift _ _ hw
  obtain ⟨jk, hfk, hpbk, hjk, hgjk, hjk₁, -⟩ := exists_projectiveStageModel_baseChange D c f n j
    hjf hk fi g ji hfi hpb hji hgj g' (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hcl : IsClosedImmersion jk :=
    (isClosedImmersion_overPullback_map_iff n fi ji hji (D.map hk) _ _ jk
      (IsPullback.of_hasPullback (D.map hk) fi).flip hjk hjk₁.symm).1 hk'
  exact ⟨k, _, _, g', ⟨n, jk, hcl, hjk⟩, hpbk⟩

end StageModel

/-! ### `𝔸¹_K` as the limit of `𝔸¹` over the finitely generated subrings of `K` -/

section LineLimit

variable (K : Type u) [Field K]

/-- The finitely generated subrings of `K`, indexed by finite subsets. -/
def subringDiag : Finset K ⥤ CommRingCat.{u} where
  obj s := CommRingCat.of (Algebra.adjoin ℤ (s : Set K))
  map {s t} h := CommRingCat.ofHom
    (Subalgebra.inclusion (Algebra.adjoin_mono (Finset.coe_subset.mpr (leOfHom h)))).toRingHom

/-- The cocone with vertex `K`. -/
def subringCocone : Cocone (subringDiag K) where
  pt := CommRingCat.of K
  ι := { app := fun s => CommRingCat.ofHom (Algebra.adjoin ℤ (s : Set K)).val.toRingHom }

/-- The polynomial ring functor. -/
def polyFunctor : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj R := CommRingCat.of (MvPolynomial PUnit.{u+1} R)
  map φ := CommRingCat.ofHom (MvPolynomial.map φ.hom)
  map_id R := CommRingCat.hom_ext (RingHom.ext fun x => MvPolynomial.map_id x)
  map_comp f g := CommRingCat.hom_ext (RingHom.ext fun x => (MvPolynomial.map_map _ _ x).symm)

/-- `K[X]` is the filtered colimit of the `A[X]`, `A ⊆ K` finitely generated. -/
noncomputable def isColimitPolyCocone : IsColimit (polyFunctor.mapCocone (subringCocone K)) := by
  have := reflectsColimit_of_reflectsIsomorphisms (subringDiag K ⋙ polyFunctor)
    (forget CommRingCat)
  refine isColimitOfReflects (forget CommRingCat) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
  · intro x
    classical
    let x' : MvPolynomial PUnit.{u+1} K := x
    have hx : x' ∈ Set.range (MvPolynomial.map (σ := PUnit.{u+1})
        (Algebra.adjoin ℤ ((x'.coeffs : Finset K) : Set K)).val.toRingHom) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro a ha
      exact ⟨⟨a, Algebra.subset_adjoin ha⟩, rfl⟩
    obtain ⟨y, hy⟩ := hx
    exact ⟨x'.coeffs, y, hy.symm⟩
  · intro i x y h
    have hinj : Function.Injective (MvPolynomial.map (σ := PUnit.{u+1})
        (Algebra.adjoin ℤ (i : Set K)).val.toRingHom) :=
      MvPolynomial.map_injective _ Subtype.val_injective
    have hxy : x = y := hinj h
    exact ⟨i, 𝟙 i, by rw [hxy]⟩

/-- The diagram of affine lines over the finitely generated subrings of `K`. -/
def lineDiag : (Finset K)ᵒᵖ ⥤ Scheme.{u} :=
  (subringDiag K).op ⋙ Scheme.Spec ⋙ AffineSpace.functor.obj (Opposite.op PUnit.{u+1})

/-- The cone over `lineDiag K` with vertex `𝔸¹_K`. -/
def lineCone : Cone (lineDiag K) :=
  (AffineSpace.functor.obj (Opposite.op PUnit.{u+1})).mapCone
    (Scheme.Spec.mapCone (subringCocone K).op)

theorem lineCone_pt : (lineCone K).pt = Line K := rfl

/-- `𝔸¹_K` is the limit of the `𝔸¹_A` for `A ⊆ K` finitely generated. -/
noncomputable def isLimitLineCone : IsLimit (lineCone K) := by
  let E : (Finset K)ᵒᵖ ⥤ Scheme.{u} := (subringDiag K ⋙ polyFunctor).op ⋙ Scheme.Spec
  let c2 : Cone E := Scheme.Spec.mapCone (polyFunctor.mapCocone (subringCocone K)).op
  have h2 : IsLimit c2 := isLimitOfPreserves _ (isColimitPolyCocone K).op
  let α : lineDiag K ≅ E := NatIso.ofComponents
    (fun s => AffineSpace.SpecIso PUnit.{u+1} ((subringDiag K).obj s.unop)) (by
      intro s t e
      have h := AffineSpace.map_SpecMap (n := PUnit.{u+1}) ((subringDiag K).map e.unop)
      change AffineSpace.map PUnit.{u+1} (Spec.map ((subringDiag K).map e.unop)) ≫ _ =
        _ ≫ Spec.map ((subringDiag K ⋙ polyFunctor).map e.unop)
      rw [h]
      simp [polyFunctor])
  let e : (Cone.postcompose α.hom).obj (lineCone K) ≅ c2 :=
    Cone.ext (AffineSpace.SpecIso PUnit.{u+1} (CommRingCat.of K)) (by
      intro s
      have h := AffineSpace.map_SpecMap (n := PUnit.{u+1}) ((subringCocone K).ι.app s.unop)
      change AffineSpace.map PUnit.{u+1} (Spec.map ((subringCocone K).ι.app s.unop)) ≫ _ =
        _ ≫ Spec.map ((polyFunctor.mapCocone (subringCocone K)).ι.app s.unop)
      have hα : α.hom.app s = (AffineSpace.SpecIso PUnit.{u+1}
        ((subringDiag K).obj s.unop)).hom := rfl
      rw [h, hα]
      simp [polyFunctor]
      rfl)
  exact (IsLimit.postcomposeHomEquiv α (lineCone K)) (IsLimit.ofIsoLimit h2 e.symm)

instance isAffine_lineDiag (s : (Finset K)ᵒᵖ) : IsAffine ((lineDiag K).obj s) :=
  @IsAffine.of_isIso _ _ (AffineSpace.SpecIso PUnit.{u+1} ((subringDiag K).obj s.unop)).hom
    (Iso.isIso_hom _) inferInstance

instance isLocallyNoetherian_line : IsLocallyNoetherian (Line K) :=
  LocallyOfFiniteType.isLocallyNoetherian (Line.toSpec K)

theorem finitePresentation_of_isProjectiveMorphism_line {X : Scheme.{u}} (f : X ⟶ Line K)
    (hf : IsProjectiveMorphism f) : FinitePresentation f := by
  have hp := isProper_of_isProjectiveMorphism f hf
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- **A projective morphism to `𝔸¹_K` descends to `𝔸¹_A` for a finitely generated subring
`A ⊆ K`.** -/
theorem exists_projective_stage {X : Scheme.{u}} (f : X ⟶ Line K)
    (hf : IsProjectiveMorphism f) :
    ∃ (s : Finset K) (T : Scheme.{u})
      (fT : T ⟶ 𝔸(PUnit.{u+1}; Spec (CommRingCat.of (Algebra.adjoin ℤ (s : Set K)))))
      (g : X ⟶ T), IsProjectiveMorphism fT ∧
        IsPullback g f fT (AffineSpace.map PUnit.{u+1}
          (Spec.map (CommRingCat.ofHom (Algebra.adjoin ℤ (s : Set K)).val.toRingHom))) := by
  have : ∀ {s t : (Finset K)ᵒᵖ} (e : s ⟶ t), IsAffineHom ((lineDiag K).map e) :=
    fun e => inferInstance
  have : ∀ s : (Finset K)ᵒᵖ, CompactSpace ((lineDiag K).obj s) := fun s => inferInstance
  have : ∀ s : (Finset K)ᵒᵖ, QuasiSeparatedSpace ((lineDiag K).obj s) := fun s => inferInstance
  obtain ⟨i, Xi, fi, g, hproj, hpb⟩ := exists_projective_stageModel (lineDiag K) (lineCone K)
    (isLimitLineCone K) f (finitePresentation_of_isProjectiveMorphism_line K f hf) hf
  exact ⟨i.unop, Xi, fi, g, hproj, hpb⟩

end LineLimit

end KLOS.Lsim

end
