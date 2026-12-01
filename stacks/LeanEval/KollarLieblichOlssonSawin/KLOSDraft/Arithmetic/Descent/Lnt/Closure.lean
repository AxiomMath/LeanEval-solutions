module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSetting
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.SetupLemmas.ProjCompare
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceNoetherian.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
public import StacksFrontier.AlgebraicGeometry.Duality.Lichtenbaum.VarietyTopCohomology

set_option maxSynthPendingDepth 3

/-!
# Lang–Néron route, node L2a: projective compactification of the family

For a `KLOS.Neron.Setting k U T j π` we construct an integral scheme `S₀`, projective over `k`,
with a morphism `p₀ : S₀ ⟶ ℙ¹_k` and an open immersion `ι₀ : T ⟶ S₀` identifying `T` with
`p₀⁻¹(U)` (`exists_projectiveCompactification`).

`S₀` is the scheme-theoretic image of the locally closed immersion
`T ↪ ℙᴺ_U ↪ ℙᴺ_{ℙ¹}` (Mathlib's `Scheme.Hom.image`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  KLOS.LeanEvalDefs

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace KLOS.Descent.Lnt

section General

variable {T V W : Scheme.{u}}

/-- The scheme-theoretic image of a quasi-compact morphism from a reduced scheme is reduced. -/
theorem isReduced_image (φ : T ⟶ W) [QuasiCompact φ] [IsReduced T] : IsReduced φ.image := by
  refine ⟨fun O => isReduced_of_injective (φ.toImage.app O).hom ?_⟩
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine φ.image.IsSheaf.section_ext fun x hx => ?_
  obtain ⟨_, ⟨V, ⟨U, hU, rfl⟩, rfl⟩, hxV, hVU⟩ :=
    (W.isBasis_affineOpens.of_isInducing φ.imageι.isEmbedding.isInducing).exists_subset_of_mem_open
      hx O.isOpen
  refine ⟨φ.imageι ⁻¹ᵁ U, hVU, hxV, ?_⟩
  refine φ.toImage_app_injective ⟨U, hU⟩ ?_
  rw [← ConcreteCategory.comp_apply, φ.toImage.naturality]
  simp [hs]

/-- The scheme-theoretic image of a quasi-compact morphism from an integral scheme is integral. -/
theorem isIntegral_image [IsIntegral T] (φ : T ⟶ W) [QuasiCompact φ] :
    IsIntegral φ.image := by
  haveI := isReduced_image φ
  have : IrreducibleSpace φ.image := by
    refine (irreducibleSpace_def _).mpr ?_
    rw [Set.top_eq_univ, ← φ.toImage.denseRange.closure_range, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ T).image _
      φ.toImage.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- If `i : T ⟶ V` is a closed immersion and `g : V ⟶ W` an open immersion with `i ≫ g`
quasi-compact, then `T` is the preimage of `V` in the scheme-theoretic image of `i ≫ g`. -/
theorem isPullback_toImage (i : T ⟶ V) [IsClosedImmersion i] (g : V ⟶ W) [IsOpenImmersion g]
    [IsReduced T] [QuasiCompact (i ≫ g)] :
    IsPullback (i ≫ g).toImage i (i ≫ g).imageι g := by
  set φ := i ≫ g with hφ
  have hcomm : φ.toImage ≫ φ.imageι = i ≫ g := φ.toImage_imageι
  haveI := isReduced_image φ
  haveI : IsReduced (pullback φ.imageι g) := isReduced_of_isOpenImmersion (pullback.fst φ.imageι g)
  let l : T ⟶ pullback φ.imageι g := pullback.lift φ.toImage i hcomm
  haveI : IsClosedImmersion l := by
    have : IsClosedImmersion (l ≫ pullback.snd φ.imageι g) := by
      rw [show l ≫ pullback.snd φ.imageι g = i from pullback.lift_snd _ _ _]
      infer_instance
    exact IsClosedImmersion.of_comp l (pullback.snd φ.imageι g)
  haveI : Surjective l := by
    have hrange : Set.range φ.imageι ⊆ closure (Set.range φ) := by
      have h1 : Set.range φ.imageι = (φ.ker.support : Set W) := φ.ker.range_subschemeι
      rw [h1]
      exact φ.support_ker.le
    refine ⟨fun p => ?_⟩
    have hcond : φ.imageι (pullback.fst φ.imageι g p) = g (pullback.snd φ.imageι g p) := by
      have := congrArg (fun f => f p) (pullback.condition (f := φ.imageι) (g := g))
      exact this
    set s := pullback.fst φ.imageι g p with hs
    set v := pullback.snd φ.imageι g p with hv
    have hv1 : v ∈ closure (Set.range i) := by
      rw [g.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image]
      show g v ∈ closure (g '' Set.range i)
      rw [← hcond, ← Set.range_comp]
      exact hrange ⟨s, rfl⟩
    rw [(‹IsClosedImmersion i›).isClosedEmbedding.isClosed_range.closure_eq] at hv1
    obtain ⟨t, ht⟩ := hv1
    have hst : s = φ.toImage t := by
      apply φ.imageι.isEmbedding.injective
      rw [hcond, ← ht]
      have := congrArg (fun f => f t) hcomm
      exact this.symm
    refine ⟨t, (pullback.fst φ.imageι g).isOpenEmbedding.injective ?_⟩
    rw [← hs, hst]
    exact congrArg (fun f => f t) (pullback.lift_fst φ.toImage i hcomm)
  haveI : IsIso l := isIso_of_isClosedImmersion_of_surjective l
  exact IsPullback.of_iso_pullback ⟨hcomm⟩ (asIso l) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end General

section Main

open KLOS.Neron

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- The total space `T` has dimension `2`. -/
theorem topologicalKrullDim_total (h : GSetting k Cb U T cb j π) : topologicalKrullDim T = 2 := by
  haveI := h.isOpenImmersion
  haveI := h.smooth
  haveI : Nonempty T := h.isIntegral_T.nonempty
  haveI := h.cbSmooth
  haveI : SmoothOfRelativeDimension (1 + (0 + 1)) (π ≫ j ≫ cb) := inferInstance
  have := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (1 + (0 + 1))
    (π ≫ j ≫ cb)
  rw [this]; norm_num

/-- **Node L2a.** A projective integral compactification `S₀` of `T` over `ℙ¹_k`, with
`T = p₀⁻¹(U)` open in `S₀`. -/
theorem exists_projectiveCompactification (h : GSetting k Cb U T cb j π) :
    ∃ (S₀ : Scheme.{u}) (f₀ : S₀ ⟶ Spec (.of k)) (p₀ : S₀ ⟶ Cb) (ι₀ : T ⟶ S₀),
      IsIntegral S₀ ∧ IsProjectiveHom f₀ ∧ p₀ ≫ cb = f₀ ∧ IsOpenImmersion ι₀ ∧
      IsPullback ι₀ π p₀ j ∧ IsDominant p₀ ∧ topologicalKrullDim S₀ = 2 := by
  haveI := h.isOpenImmersion
  haveI := h.isIntegral_T
  obtain ⟨N, i, hi, hiπ⟩ := h.projective
  set W : Scheme.{u} := projectiveSpaceOver N Cb with hW
  set q : W ⟶ Cb := W ↘ Cb with hq
  let e := projectiveSpaceOverBaseChangeIso N j
  let i' : T ⟶ pullback q j := i ≫ e.inv
  let g : pullback q j ⟶ W := pullback.fst q j
  haveI : IsClosedImmersion i' := inferInstance
  haveI : IsOpenImmersion g := inferInstance
  have hi'snd : i' ≫ pullback.snd q j = π := by
    have h1 : e.inv ≫ pullback.snd q j = (projectiveSpaceOver N U ↘ U) := by
      rw [← projectiveSpaceOverBaseChangeIso_hom_over N j, Iso.inv_hom_id_assoc]
    simp only [i', Category.assoc, h1, hiπ]
  haveI := h.cbIntegral
  haveI := h.isNoetherian_Cb
  haveI : IsNoetherian W := projectiveSpaceOver_isNoetherian N Cb
  haveI := h.compactSpace_T
  haveI : QuasiCompact (i' ≫ g) := inferInstance
  haveI : IsImmersion (i' ≫ g) := inferInstance
  set φ := i' ≫ g with hφ
  have hpb : IsPullback φ.toImage π (φ.imageι ≫ q) j := by
    have := (isPullback_toImage i' g).paste_vert (IsPullback.of_hasPullback q j)
    rwa [hi'snd] at this
  have hproj : IsProjectiveHom (φ.imageι ≫ q ≫ cb) := by
    have hq' : IsProjectiveMorphism q := ⟨N, 𝟙 _, inferInstance, Category.id_comp _⟩
    obtain ⟨n, c, hc, hcq⟩ := isProjectiveHom_of_isProjectiveMorphism
      (hq'.comp h.cbProjective)
    exact ⟨n, φ.imageι ≫ c, inferInstance, by rw [hcq, Category.assoc]⟩
  refine ⟨φ.image, φ.imageι ≫ q ≫ cb, φ.imageι ≫ q, φ.toImage, isIntegral_image φ,
    hproj, by simp, inferInstance, hpb, ?_, ?_⟩
  · rw [isDominant_iff]
    obtain ⟨u₀⟩ := h.nonempty
    have hd : Dense (Set.range j.base) :=
      j.isOpenEmbedding.isOpen_range.dense ⟨_, u₀, rfl⟩
    refine hd.mono ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨t, rfl⟩ := h.surjective_base u
    refine ⟨φ.toImage.base t, ?_⟩
    have := congrArg (fun f => f t) hpb.w
    exact this
  · haveI : Nonempty T := h.isIntegral_T.nonempty
    haveI := isIntegral_image φ
    haveI : LocallyOfFiniteType (φ.imageι ≫ q ≫ cb) :=
      locallyOfFiniteType_of_isProjectiveHom hproj
    rw [Stacks.Duality.Lichtenbaum.topologicalKrullDim_eq_of_isOpenImmersion k φ.toImage (φ.imageι ≫ q ≫ cb)]
    exact topologicalKrullDim_total h

end Main

end KLOS.Descent.Lnt

end
