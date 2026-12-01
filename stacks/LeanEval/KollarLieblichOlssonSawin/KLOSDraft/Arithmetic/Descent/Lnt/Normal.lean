module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.NormalStein
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSetting
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.NormalAlgClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.FunctionField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.TGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.BaseU
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.SetupLemmas.ProjCompare
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Normalization
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
public import StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Projective
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.AffineBase
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalizationDescent

set_option maxSynthPendingDepth 3

/-!
# Lang–Néron route, node L2b: the normal model

Given a projective compactification `S₀` of `T` over `ℙ¹` (node L2a), its normalisation `S₁`
is a normal projective model, `NPVar`, containing `T` as `p₁⁻¹(U)`, with `p₁_* 𝒪 = 𝒪_{ℙ¹}` and
`dim S₁ = 2`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Descent.Lnt

open KLOS.Neron

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- Normalisation of the compactification: normal, integral, finite birational over `S₀`. -/
theorem exists_normalization {S₀ : Scheme.{u}} [IsIntegral S₀] {f₀ : S₀ ⟶ Spec (.of k)}
    (hf₀ : IsProjectiveHom f₀) {n : ℕ} (hdim : topologicalKrullDim S₀ = n) :
    ∃ (S₁ : Scheme.{u}) (ν : S₁ ⟶ S₀), IsIntegral S₁ ∧ IsNormal S₁ ∧ IsFinite ν ∧
      IsBirational ν ∧ IsDominant ν ∧ topologicalKrullDim S₁ = n := by
  haveI := locallyOfFiniteType_of_isProjectiveHom hf₀
  haveI : IsIntegral (normalizationSchemeOverField k f₀) := inferInstance
  refine ⟨normalizationSchemeOverField k f₀, normalizationOverField k f₀, inferInstance, ?_,
    isFinite_normalizationOverField k f₀, ?_, isDominant_normalizationOverField k f₀,
    Stacks.Chow.topologicalKrullDim_normalizationSchemeOverField f₀ hdim⟩
  · exact Scheme.isNormal_normalizationScheme S₀ _
  · exact Scheme.isBirational_normalization S₀ _

/-- `S₁` is projective over `k` when `ν` is finite and `S₀` is projective. -/
theorem isProjectiveHom_of_isFinite {S₀ S₁ : Scheme.{u}} {f₀ : S₀ ⟶ Spec (.of k)}
    (hf₀ : IsProjectiveHom f₀) (ν : S₁ ⟶ S₀) [IsFinite ν] : IsProjectiveHom (ν ≫ f₀) := by
  have h1 : IsProjective ν := Stacks.FiniteMorphismProjective.isProjective_of_isFinite ν
  have h2 : IsProjective f₀ := (isProjectiveMorphism_of_isProjectiveHom hf₀).isProjective
  exact isProjectiveHom_of_isProjectiveMorphism
    (isProjectiveMorphism_of_isProjective_of_isAffine _ (h1.comp h2))

/-- A finite birational morphism is an isomorphism over a normal open. -/
theorem isIso_restrict_of_normal {S₀ S₁ : Scheme.{u}} [IsIntegral S₀] [IsIntegral S₁]
    (ν : S₁ ⟶ S₀) [IsFinite ν] [IsDominant ν] (hν : IsBirational ν) (O : S₀.Opens)
    [Nonempty O] [IsNormal O.toScheme] : IsIso (ν ∣_ O) := by
  haveI : Nonempty (ν ⁻¹ᵁ O) := by
    obtain ⟨x, hx⟩ := (inferInstance : Nonempty O)
    obtain ⟨y, hy⟩ := (Scheme.Hom.denseRange ν).exists_mem_open
      O.isOpen ⟨x, hx⟩
    exact ⟨⟨y, by simpa using hy⟩⟩
  exact isIso_of_isIntegralHom_of_isBirational_of_isNormal (ν ∣_ O) (hν.morphismRestrict O)

/-- Stein: `p_* 𝒪_S = 𝒪_Y` for `S` integral, `p` proper dominant to a normal noetherian integral
`Y` with `K(Y)` algebraically closed in `K(S)`. -/
theorem bijective_app_of_algClosed {S Y : Scheme.{u}} [IsIntegral S] [IsIntegral Y] [IsNormal Y]
    [IsLocallyNoetherian Y] (p : S ⟶ Y) [IsProper p] [IsDominant p]
    (halg : letI := (dominantFunctionFieldMap p).toAlgebra
      ∀ a : S.functionField, IsAlgebraic Y.functionField a →
        a ∈ Set.range (algebraMap Y.functionField S.functionField))
    (V : Y.Opens) : Function.Bijective (p.app V).hom := by
  exact bijective_app_of_algClosed' p halg V

/-- `K(U)` is algebraically closed in `K(T)` (geometrically integral generic fibre). -/
theorem mem_range_of_isAlgebraic_setting (h : GSetting k Cb U T cb j π) [IsIntegral T] [IsIntegral U]
    [IsDominant π] :
    letI := (dominantFunctionFieldMap π).toAlgebra
    ∀ a : T.functionField, IsAlgebraic U.functionField a →
      a ∈ Set.range (algebraMap U.functionField T.functionField) := by
  haveI := h.isOpenImmersion
  haveI := h.isIntegral_U
  haveI : CharZero U.functionField :=
    charZero_functionField_of_hom (j ≫ cb)
  refine mem_range_of_integral_fibres π ?_
  intro N _ _
  have hc : ConnectedSpace (pullback π (yN (U := U) N) : Scheme.{u}) := h.connected N _
  haveI := h.smooth
  haveI : SmoothOfRelativeDimension 1 (pullback.snd π (yN (U := U) N)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback π _) h.smooth
  haveI hsm : Smooth (pullback.snd π (yN (U := U) N)) :=
    SmoothOfRelativeDimension.smooth 1 _
  exact @Stacks.Chow.isIntegral_of_connectedSpace_of_smooth N _ _
    (pullback.snd π (yN (U := U) N)) hsm hc

theorem isDominant_of_isOpenImmersion {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsOpenImmersion f] : IsDominant f :=
  ⟨by
    have := (f.isOpenEmbedding.isOpen_range).dense
      (Set.range_nonempty f)
    simpa [DenseRange] using this⟩

/-- The function field map of an open immersion of integral schemes is bijective. -/
theorem bijective_functionFieldMap_openImmersion {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsOpenImmersion f] [IsDominant f] :
    Function.Bijective (dominantFunctionFieldMap f) := by
  refine Stacks.Chow.bijective_dominantFunctionFieldMap_of_isBirational f ?_
  refine isBirational_of_bijOn_of_isIso_stalkMap f ?_ ?_
  · rw [genericPoints_eq_singleton, genericPoints_eq_singleton, Set.bijOn_singleton]
    exact genericPoint_eq_of_isOpenImmersion f
  · intro x _
    infer_instance

/-- Transfer of algebraic closedness of the function field along open immersions. -/
theorem halg_transfer {S Y : Scheme.{u}} [IsIntegral S] [IsIntegral Y] [IsIntegral T]
    [IsIntegral U] (p : S ⟶ Y) [IsDominant p] [IsDominant π] (ι : T ⟶ S) (j' : U ⟶ Y)
    [IsOpenImmersion ι] [IsOpenImmersion j'] (hc : ι ≫ p = π ≫ j')
    (hπ : letI := (dominantFunctionFieldMap π).toAlgebra
      ∀ a : T.functionField, IsAlgebraic U.functionField a →
        a ∈ Set.range (algebraMap U.functionField T.functionField)) :
    letI := (dominantFunctionFieldMap p).toAlgebra
    ∀ a : S.functionField, IsAlgebraic Y.functionField a →
      a ∈ Set.range (algebraMap Y.functionField S.functionField) := by
  intro a ha
  letI := (dominantFunctionFieldMap p).toAlgebra
  haveI : IsDominant ι := isDominant_of_isOpenImmersion ι
  haveI : IsDominant j' := isDominant_of_isOpenImmersion j'
  have hcomp : (dominantFunctionFieldMap ι).comp (dominantFunctionFieldMap p) =
      (dominantFunctionFieldMap π).comp (dominantFunctionFieldMap j') := by
    rw [← Stacks.Chow.dominantFunctionFieldMap_comp, ← Stacks.Chow.dominantFunctionFieldMap_comp]
    exact Stacks.Chow.dominantFunctionFieldMap_congr _ _ hc
  obtain ⟨q, hq0, hq⟩ := ha
  let b := dominantFunctionFieldMap ι a
  letI := (dominantFunctionFieldMap π).toAlgebra
  have hb : IsAlgebraic U.functionField b := by
    refine ⟨q.map (dominantFunctionFieldMap j'), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff (dominantFunctionFieldMap j').injective).mpr hq0
    · have h1 := congrArg (dominantFunctionFieldMap ι) hq
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have e : (algebraMap U.functionField T.functionField).comp (dominantFunctionFieldMap j') =
          (dominantFunctionFieldMap ι).comp (dominantFunctionFieldMap p) := hcomp.symm
      rw [e]
      rw [map_zero] at h1
      exact h1
  obtain ⟨u, hu⟩ := hπ b hb
  obtain ⟨c, rfl⟩ := (bijective_functionFieldMap_openImmersion j').2 u
  refine ⟨c, (bijective_functionFieldMap_openImmersion ι).1 ?_⟩
  have := congrArg (fun g => g c) hcomp
  simp only [RingHom.comp_apply] at this
  show dominantFunctionFieldMap ι (dominantFunctionFieldMap p c) = dominantFunctionFieldMap ι a
  rw [this]; exact hu

theorem npvar_algClosed {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) :
    letI := (inferInstance : IrreducibleSpace X); letI := functionFieldAlgebra f
    ∀ a : X.functionField, IsAlgebraic k a → a ∈ Set.range (algebraMap k X.functionField) := by
  intro a ha
  letI := functionFieldAlgebra f
  exact minpoly.mem_range_of_degree_eq_one k a
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral))

theorem isNormal_of_iso' {X Y : Scheme.{u}} (e : X ≅ Y) [IsNormal X] : IsNormal Y :=
  isNormal_of_openCover (Scheme.coverOfIsIso e.hom) (fun (_ : PUnit.{u + 1}) => (inferInstance : IsNormal X))

/-- **Node L2b.** -/
theorem exists_normalModel_of_compactification (h : GSetting k Cb U T cb j π)
    {S₀ : Scheme.{u}} [IsIntegral S₀] {f₀ : S₀ ⟶ Spec (.of k)} (hf₀ : IsProjectiveHom f₀)
    {p₀ : S₀ ⟶ Cb} (hp₀ : p₀ ≫ cb = f₀) [IsDominant p₀]
    {ι₀ : T ⟶ S₀} [IsOpenImmersion ι₀] (hpb : IsPullback ι₀ π p₀ j)
    (hdim : topologicalKrullDim S₀ = 2) :
    ∃ (S₁ : Scheme.{u}) (f₁ : S₁ ⟶ Spec (.of k)) (p₁ : S₁ ⟶ Cb) (ι₁ : T ⟶ S₁)
      (_ : NPVar S₁ k f₁),
      p₁ ≫ cb = f₁ ∧ IsOpenImmersion ι₁ ∧ IsPullback ι₁ π p₁ j ∧
      (∀ V : Cb.Opens, Function.Bijective (p₁.app V).hom) ∧
      topologicalKrullDim S₁ = 2 := by
  haveI := h.isIntegral_T
  haveI := h.isNormal_T
  haveI := h.isIntegral_U
  obtain ⟨S₁, ν, hI, hN, hF, hB, hD, hdim₁⟩ := exists_normalization hf₀ hdim
  haveI := hI
  haveI := hF
  haveI := hD
  haveI := hN
  set O := ι₀.opensRange with hO
  haveI : Nonempty O := ⟨⟨ι₀ (Classical.choice inferInstance), Set.mem_range_self _⟩⟩
  let e : T ≅ O.toScheme := ι₀.isoOpensRange
  haveI : IsNormal O.toScheme := isNormal_of_iso' e
  haveI : IsIso (ν ∣_ O) := isIso_restrict_of_normal ν hB O
  have he : e.hom ≫ O.ι = ι₀ := Scheme.Hom.isoOpensRange_hom_ι ι₀
  let g : (ν ⁻¹ᵁ O).toScheme ⟶ O.toScheme := ν ∣_ O
  have hg : g ≫ O.ι = (ν ⁻¹ᵁ O).ι ≫ ν := by simp [g]
  let ι : T ⟶ S₁ := e.hom ≫ inv g ≫ (ν ⁻¹ᵁ O).ι
  have hιπ : ι ≫ ν = ι₀ := by
    simp only [ι, Category.assoc]
    rw [← hg]; simp [he]
  have hpb' : IsPullback ι (𝟙 T) ν ι₀ := by
    refine (isPullback_morphismRestrict ν O).flip.of_iso
      ((asIso g).trans e.symm) (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [ι]
    · simp [g]
    · simp
    · simp [← he]
  have hpb'' : IsPullback ι π (ν ≫ p₀) j := by
    simpa using hpb'.paste_vert hpb
  have hf₁ : IsProjectiveHom (ν ≫ f₀) := isProjectiveHom_of_isFinite hf₀ ν
  have hp₁ : (ν ≫ p₀) ≫ cb = ν ≫ f₀ := by rw [Category.assoc, hp₀]
  haveI : IsOpenImmersion ι := by
    infer_instance
  refine ⟨S₁, ν ≫ f₀, ν ≫ p₀, ι, ⟨inferInstance, inferInstance, ?_, hf₁, ?_⟩, hp₁, inferInstance,
    hpb'', ?_, hdim₁⟩
  · exact isNormalScheme_of_isNormal S₁
  · exact npvar_algClosed _
  · haveI := h.isOpenImmersion
    haveI := h.cbIntegral
    haveI := h.smooth_cb
    haveI := h.isNormal_Cb
    haveI := h.isLocallyNoetherian_Cb
    haveI := h.isSeparated_cb
    haveI : IsProper (ν ≫ f₀) := isProper_of_isProjectiveHom hf₁
    haveI : IsProper (ν ≫ p₀) := by
      haveI : IsProper ((ν ≫ p₀) ≫ cb) := by rw [hp₁]; infer_instance
      exact IsProper.of_comp (ν ≫ p₀) (cb)
    haveI : Surjective π := ⟨h.surjective_base⟩
    haveI : IsDominant π := inferInstance
    intro V
    exact bijective_app_of_algClosed (ν ≫ p₀)
      (halg_transfer (ν ≫ p₀) ι j hpb''.w (mem_range_of_isAlgebraic_setting h)) V

end KLOS.Descent.Lnt

end
