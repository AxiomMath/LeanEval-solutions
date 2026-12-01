module

public import StacksFrontier.AlgebraicGeometry.Quot.C1746Private.NoetherianApproximation.ProjectiveImmersionStageModel
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.ClosedImmersion

set_option maxSynthPendingDepth 3

/-!
# Closed projective stage models

Closed-immersion variant of `AlgebraicGeometry.exists_projectiveStageModel_isImmersion`
(Stacks 01ZP): a projective stage model of a closed immersion `j : X ⟶ ℙⁿ_S` is, at a later stage,
a model by a closed immersion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace KLOS.Ji

open AlgebraicGeometry

theorem isPullback_projectiveSpaceOver_map (n : ℕ) {S' S : Scheme.{u}} (g : S' ⟶ S) :
    IsPullback (projectiveSpaceOverMap n g) (projectiveSpaceOver n S' ↘ S')
      (projectiveSpaceOver n S ↘ S) g :=
  isPullback_projectiveSpaceOverMap n g

/-- The base change of `ji : X_i ⟶ ℙⁿ_S` along `p : T ⟶ S` is a closed immersion iff the
corresponding model `jt` is. -/
theorem isClosedImmersion_overPullback_map_iff (n : ℕ) {S Xi : Scheme.{u}} (fi : Xi ⟶ S)
    (ji : Xi ⟶ projectiveSpaceOver n S) (hji : ji ≫ (projectiveSpaceOver n S ↘ S) = fi)
    {T Xt : Scheme.{u}} (p : T ⟶ S) (ft : Xt ⟶ T) (gt : Xt ⟶ Xi)
    (jt : Xt ⟶ projectiveSpaceOver n T) (hpb : IsPullback gt ft fi p)
    (hjt : jt ≫ (projectiveSpaceOver n T ↘ T) = ft)
    (hgj : gt ≫ ji = jt ≫ projectiveSpaceOverMap n p) :
    IsClosedImmersion ((Over.pullback p).map
      (Over.homMk ji hji : Over.mk fi ⟶ Over.mk (projectiveSpaceOver n S ↘ S))).left ↔
      IsClosedImmersion jt := by
  have hP := isPullback_projectiveSpaceOver_map n p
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

section Model

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  {X : Scheme.{u}} (f : X ⟶ c.pt) (n : ℕ) (j : X ⟶ projectiveSpaceOver n c.pt)
  (hj : j ≫ (projectiveSpaceOver n c.pt ↘ c.pt) = f)
  [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]

include hj in
/-- **A closed projective stage model exists.** -/
theorem exists_projectiveStageModel_isClosedImmersion [EssentiallySmall.{u} I] (hc : IsLimit c)
    (hf : FinitePresentation f) [IsClosedImmersion j] :
    ∃ (k : I) (Xk : Scheme.{u}) (fk : Xk ⟶ D.obj k) (g' : X ⟶ Xk)
      (jk : Xk ⟶ projectiveSpaceOver n (D.obj k)),
      FinitePresentation fk ∧ IsPullback g' f fk (c.π.app k) ∧
      jk ≫ (projectiveSpaceOver n (D.obj k) ↘ D.obj k) = fk ∧
      g' ≫ jk = j ≫ projectiveSpaceOverMap n (c.π.app k) ∧ IsClosedImmersion jk := by
  obtain ⟨i, Xi, fi, g, ji, hfi, hpb, hji, hgj⟩ := exists_projectiveStageModel D c f n j hj hc hf
  have : QuasiCompact fi := hfi.2.1
  have : QuasiSeparated fi := hfi.2.2
  have : LocallyOfFinitePresentation fi := hfi.1
  have : CompactSpace Xi := QuasiCompact.compactSpace_of_compactSpace fi
  have : QuasiSeparatedSpace Xi := quasiSeparatedSpace_of_quasiSeparated fi
  have hPfp := ProjectiveQuot.finitePresentation_projectiveSpaceOver n (D.obj i)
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
    (isClosedImmersion_overPullback_map_iff n fi ji hji (c.π.app i) f g j hpb hj hgj).2
      inferInstance
  obtain ⟨k, hk, hk'⟩ := exists_isClosedImmersion_baseChange_of_isLimit D c hc i X₀ Y₀ f₀
  have hw : (f ≫ c.π.app k) ≫ D.map hk = g ≫ fi := by
    rw [Category.assoc, c.w hk, hpb.w]
  let g' : X ⟶ pullback (D.map hk) fi := pullback.lift _ _ hw
  obtain ⟨jk, hfk, hpbk, hjk, hgjk, hjk₁, -⟩ := exists_projectiveStageModel_baseChange D c f n j
    hj hk fi g ji hfi hpb hji hgj g' (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  refine ⟨k, _, _, g', jk, hfk, hpbk, hjk, hgjk, ?_⟩
  exact (isClosedImmersion_overPullback_map_iff n fi ji hji (D.map hk) _ _ jk
    (IsPullback.of_hasPullback (D.map hk) fi).flip hjk hjk₁.symm).1 hk'

end Model

/-- Base change of a closed projective model `ji : X_i ⟶ ℙⁿ_S` along `p : T₀ ⟶ S`, where the
cartesian square of `X` over `S` factors through `q : T ⟶ T₀`. -/
theorem exists_closedImmersion_model_baseChange (n : ℕ) {S Xi X T T₀ : Scheme.{u}}
    (fi : Xi ⟶ S) (ji : Xi ⟶ projectiveSpaceOver n S) (hji : ji ≫ (projectiveSpaceOver n S ↘ S) = fi)
    (hfi : FinitePresentation fi) [IsClosedImmersion ji] (p : T₀ ⟶ S) (q : T ⟶ T₀)
    (f : X ⟶ T) (g : X ⟶ Xi) (j : X ⟶ projectiveSpaceOver n T)
    (hj : j ≫ (projectiveSpaceOver n T ↘ T) = f)
    (hpb : IsPullback g f fi (q ≫ p))
    (hgj : g ≫ ji = j ≫ projectiveSpaceOverMap n (q ≫ p)) :
    ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ T₀) (g₀ : X ⟶ X₀) (j₀ : X₀ ⟶ projectiveSpaceOver n T₀),
      FinitePresentation f₀ ∧ IsPullback g₀ f f₀ q ∧
      j₀ ≫ (projectiveSpaceOver n T₀ ↘ T₀) = f₀ ∧
      g₀ ≫ j₀ = j ≫ projectiveSpaceOverMap n q ∧ IsClosedImmersion j₀ := by
  have hP := isPullback_projectiveSpaceOver_map n p
  have ht : IsPullback (pullback.snd p fi) (pullback.fst p fi) fi p :=
    (IsPullback.of_hasPullback p fi).flip
  have hw : (pullback.snd p fi ≫ ji) ≫ (projectiveSpaceOver n S ↘ S) =
      pullback.fst p fi ≫ p := by
    rw [Category.assoc, hji, ← pullback.condition]
  let j₀ := hP.lift _ _ hw
  have hj₁ : j₀ ≫ projectiveSpaceOverMap n p = pullback.snd p fi ≫ ji := hP.lift_fst _ _ hw
  have hj₂ : j₀ ≫ (projectiveSpaceOver n T₀ ↘ T₀) = pullback.fst p fi := hP.lift_snd _ _ hw
  have hw' : (f ≫ q) ≫ p = g ≫ fi := by rw [Category.assoc, ← hpb.w]
  let g₀ : X ⟶ pullback p fi := pullback.lift (f ≫ q) g hw'
  have hg₁ : g₀ ≫ pullback.fst p fi = f ≫ q := pullback.lift_fst _ _ _
  have hg₂ : g₀ ≫ pullback.snd p fi = g := pullback.lift_snd _ _ _
  refine ⟨_, pullback.fst p fi, g₀, j₀, FinitePresentation.of_isPullback ht hfi, ?_, hj₂, ?_, ?_⟩
  · have hs := hpb
    rw [← hg₂] at hs
    exact hs.of_right hg₁ ht
  · refine hP.hom_ext ?_ ?_
    · rw [Category.assoc, hj₁, ← Category.assoc, hg₂, hgj, Category.assoc,
        projectiveSpaceOverMap_comp]
    · have e : projectiveSpaceOverMap n q ≫ (projectiveSpaceOver n T₀ ↘ T₀) =
          (projectiveSpaceOver n T ↘ T) ≫ q := projectiveSpaceOverMap_fst n q
      rw [Category.assoc, hj₂, hg₁, Category.assoc, e, ← Category.assoc, hj]
  · have hsq : IsPullback (pullback.snd p fi) j₀ ji (projectiveSpaceOverMap n p) := by
      refine IsPullback.of_bot ?_ hj₁.symm hP
      rw [hj₂, hji]
      exact ht
    exact MorphismProperty.of_isPullback hsq inferInstance

end KLOS.Ji

end
