module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadProj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadDescFiber
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadDescGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSteinLine

set_option maxSynthPendingDepth 3

/-!
# Descent of generic smoothness and of generic geometric connectedness from `K` to `k`

Standalone statements about a projective morphism `f₀ : X₀ ⟶ 𝔸¹_k` and its base change
`f_K = pr₂ : X₀ ×_{𝔸¹_k} 𝔸¹_K ⟶ 𝔸¹_K` along a field extension `K ⊇ k`:

* `exists_smooth_open_of_baseChange`: if `f_K` is smooth of relative dimension `n` over a nonempty
  open of `𝔸¹_K`, then `f₀` is smooth of relative dimension `n` over a nonempty open of `𝔸¹_k`.
* `generic_conn_of_baseChange`: if the geometric fibres of `f_K` over the generic point are connected,
  so are those of `f₀`.
* `connOver_of_generic`: **Stein factorisation / Zariski connectedness**: a proper morphism
  to `𝔸¹_k`, smooth of relative dimension one over a nonempty open `Ω₀`, with connected geometric
  generic fibre, has connected geometric fibres over all of `Ω₀`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X₀ : Scheme.{u}}

/-- **Local form of generic smoothness descent.**  If `f_K` is smooth of relative dimension one over
a nonempty open `Ω ⊆ 𝔸¹_K` (so over the generic point), then every point `x` of `X₀` lying over the
generic point of `𝔸¹_k` has an open neighbourhood `V` over which `f₀` is smooth of relative dimension
one. -/
theorem exists_smooth_nhd_of_generic (f₀ : X₀ ⟶ Line k) (hf₀ : IsProjectiveMorphism f₀)
    (Ω : (Line K).Opens) (hΩ : (Ω : Set (Line K)).Nonempty)
    (hsm : SmoothOver 1 (pullback.snd f₀ (lineBC k K)) Ω) (x : X₀)
    (hx : f₀.base x = genericPoint (Line k)) :
    ∃ V : X₀.Opens, x ∈ V ∧ SmoothOfRelativeDimension 1 (V.ι ≫ f₀) := by
  haveI := isProper_of_isProjectiveMorphism f₀ hf₀
  haveI : LocallyOfFinitePresentation f₀ := inferInstance
  have hη : genericPoint (Line K) ∈ Ω := genericPoint_mem_of_nonempty Ω hΩ
  have h1 := smoothOfRelativeDimension_fiber_of_smoothOver _ Ω hsm _ hη
  have h2 := smoothOfRelativeDimension_fiber_descend f₀ (lineBC k K) _
    (genericPoint (Line k)) (lineBC_genericPoint k K) h1
  exact exists_open_smoothOfRelativeDimension_of_fiber_generic f₀ h2 x hx

/-- A morphism that is smooth of relative dimension `n` near each point of an open `O` is smooth of
relative dimension `n` over `O`. -/
theorem smoothOfRelativeDimension_restrict_of_forall {n : ℕ} {X Y : Scheme.{u}} (f : X ⟶ Y)
    (O : X.Opens)
    (h : ∀ x ∈ O, ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f)) :
    SmoothOfRelativeDimension n (O.ι ≫ f) := by
  choose! V hxV hV using h
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension n)
    (fun x : O => O.ι ⁻¹ᵁ V x.1) ?_ fun x => ?_
  · rw [eq_top_iff]
    rintro y -
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨y, hxV y.1 y.2⟩
  · have e : (O.ι ⁻¹ᵁ V x.1).ι ≫ O.ι ≫ f = (O.ι ∣_ V x.1) ≫ (V x.1).ι ≫ f := by simp
    rw [e]
    exact IsZariskiLocalAtSource.comp (hV x.1 x.2) _

/-- **Generic smoothness descends** from `K` to `k` (fpqc descent of smoothness along the faithfully
flat `𝔸¹_K ⟶ 𝔸¹_k`, `HasRingHomProperty.descendsAlong_flat`, applied to the generic fibre, plus
openness of the smooth locus of the proper morphism `f₀` (the non-smooth locus is closed and its
image under the proper map `f₀` is closed and does not contain the generic point)). -/
theorem exists_smooth_open_of_baseChange (f₀ : X₀ ⟶ Line k) (hf₀ : IsProjectiveMorphism f₀)
    (Ω : (Line K).Opens) (hΩ : (Ω : Set (Line K)).Nonempty)
    (hsm : SmoothOver 1 (pullback.snd f₀ (lineBC k K)) Ω) :
    ∃ Ω₀ : (Line k).Opens, (Ω₀ : Set (Line k)).Nonempty ∧ SmoothOver 1 f₀ Ω₀ := by
  haveI := isProper_of_isProjectiveMorphism f₀ hf₀
  let O : X₀.Opens :=
    ⨆ V : {V : X₀.Opens // SmoothOfRelativeDimension 1 (V.ι ≫ f₀)}, V.1
  let Z : Set (Line k) := f₀.base '' (O : Set X₀)ᶜ
  have hZ : IsClosed Z := f₀.isClosedMap _ O.isOpen.isClosed_compl
  have hη : genericPoint (Line k) ∉ Z := by
    rintro ⟨x, hxO, hx⟩
    obtain ⟨V, hxV, hV⟩ := exists_smooth_nhd_of_generic f₀ hf₀ Ω hΩ hsm x hx
    exact hxO (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩)
  refine ⟨⟨Zᶜ, hZ.isOpen_compl⟩, ⟨genericPoint (Line k), hη⟩, ?_⟩
  unfold SmoothOver
  refine smoothOfRelativeDimension_restrict_of_forall f₀ _ fun x hx => ?_
  have hxO : x ∈ O := by
    by_contra hxO
    exact hx ⟨x, hxO, rfl⟩
  obtain ⟨⟨V, hV⟩, hxV⟩ := TopologicalSpace.Opens.mem_iSup.mp hxO
  exact ⟨V, hxV, hV⟩

open TensorProduct in
theorem exists_amalg (κ E F : Type u) [Field κ] [Field E] [Field F] (a : κ →+* E) (b : κ →+* F) :
    ∃ (E' : Type u) (_ : Field E') (u : E →+* E') (v : F →+* E'),
      u.comp a = v.comp b := by
  letI : Algebra κ E := a.toAlgebra
  letI : Algebra κ F := b.toAlgebra
  have : Nontrivial (E ⊗[κ] F) := inferInstance
  obtain ⟨M, hM, -⟩ := Ideal.exists_le_maximal (⊥ : Ideal (E ⊗[κ] F)) bot_ne_top
  letI : Field ((E ⊗[κ] F) ⧸ M) := Ideal.Quotient.field M
  refine ⟨(E ⊗[κ] F) ⧸ M, inferInstance,
    (Ideal.Quotient.mk M).comp (Algebra.TensorProduct.includeLeftRingHom),
    (Ideal.Quotient.mk M).comp (Algebra.TensorProduct.includeRight.toRingHom), ?_⟩
  ext x
  simp only [RingHom.comp_apply]
  congr 1
  exact Algebra.TensorProduct.tmul_one_eq_one_tmul (A := E) (B := F) x

theorem exists_amalg_spec {Y : Scheme.{u}} {E F : Type u} [Field E] [Field F]
    (y₁ : Spec (.of E) ⟶ Y) (y₂ : Spec (.of F) ⟶ Y)
    (h : ∃ a b, y₁.base a = y₂.base b) :
    ∃ (E' : Type u) (_ : Field E') (u : Spec (.of E') ⟶ Spec (.of E))
      (v : Spec (.of E') ⟶ Spec (.of F)), u ≫ y₁ = v ≫ y₂ := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨⟨x₁, φ₁⟩, rfl⟩ := (Scheme.SpecToEquivOfField E Y).symm.surjective y₁
  obtain ⟨⟨x₂, φ₂⟩, rfl⟩ := (Scheme.SpecToEquivOfField F Y).symm.surjective y₂
  simp only [Scheme.SpecToEquivOfField_symm_apply, Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply] at hab
  subst hab
  obtain ⟨E', hE', u, v, huv⟩ := exists_amalg (Y.residueField x₁) E F φ₁.hom φ₂.hom
  refine ⟨E', hE', Spec.map (CommRingCat.ofHom u), Spec.map (CommRingCat.ofHom v), ?_⟩
  simp only [Scheme.SpecToEquivOfField_symm_apply]
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  ext z
  exact congrArg (fun f => f z) huv

theorem surjective_spec_field {E F : Type u} [Field E] [Field F]
    (u : Spec (.of E) ⟶ Spec (.of F)) : Surjective u := by
  refine ⟨fun z => ?_⟩
  obtain ⟨a⟩ : Nonempty (Spec (.of E)) := inferInstance
  have : Subsingleton (Spec (.of F)) := inferInstance
  exact ⟨a, Subsingleton.elim _ _⟩

theorem exists_fieldPoint (X : Scheme.{u}) (x : X) :
    ∃ (F : Type u) (_ : Field F) (g : Spec (.of F) ⟶ X), ∀ s, g.base s = x :=
  ⟨X.residueField x, inferInstance, X.fromSpecResidueField x, fun s => Scheme.fromSpecResidueField_apply x s⟩

theorem lineBC_surjective : Surjective (lineBC k K) :=
  MorphismProperty.of_isPullback (P := @Surjective) (lineBC_isPullback (k := k) (K := K)).flip
    (surjective_spec_field _)

theorem lineBC_genericPoint_aux :
    (lineBC k K).base (genericPoint (Line K)) = genericPoint (Line k) := by
  have h := (genericPoint_spec (Line K)).image (lineBC k K).continuous
  have hs : Function.Surjective (lineBC k K).base := (lineBC_surjective (k := k) (K := K)).surj
  rw [Set.image_univ, hs.range_eq, closure_univ] at h
  exact h.eq (genericPoint_spec _)

/-- A geometric point of `𝔸¹_k` over the generic point lifts to a geometric point of `𝔸¹_K` over the
generic point (amalgamate the residue field `E` with `K(t)` over `k(t)`, i.e. take a quotient of
`E ⊗_{k(t)} K(t)` by a maximal ideal); connectedness of the fibre over the larger field implies
connectedness over `E` (a continuous surjection `X_{E'} ⟶ X_E`). -/
theorem generic_conn_of_baseChange (f₀ : X₀ ⟶ Line k)
    (hK : ∀ (E : Type u) [Field E] (y : Spec (.of E) ⟶ Line K),
      (∀ x, y.base x = genericPoint (Line K)) →
        ConnectedSpace (pullback (pullback.snd f₀ (lineBC k K)) y : Scheme.{u})) :
    ∀ (E : Type u) [Field E] (y : Spec (.of E) ⟶ Line k),
      (∀ x, y.base x = genericPoint (Line k)) →
        ConnectedSpace (pullback f₀ y : Scheme.{u}) := by
  intro E _ y hy
  obtain ⟨a⟩ : Nonempty (Spec (.of E)) := inferInstance
  obtain ⟨F, _, yg, hyg⟩ := exists_fieldPoint (Line K) (genericPoint (Line K))
  obtain ⟨b⟩ : Nonempty (Spec (.of F)) := inferInstance
  obtain ⟨E', _, u, v, huv⟩ := exists_amalg_spec y (yg ≫ lineBC k K)
    ⟨a, b, by
      rw [hy a, Scheme.Hom.comp_apply, hyg, lineBC_genericPoint_aux]⟩
  let y' : Spec (.of E') ⟶ Line K := v ≫ yg
  have hy' : ∀ x, y'.base x = genericPoint (Line K) := fun x => by
    show yg (v x) = _
    exact hyg _
  have hconn := hK E' y' hy'
  have hy'lb : y' ≫ lineBC k K = u ≫ y := by
    simp only [y', Category.assoc]; exact huv.symm
  let Ψ : pullback (pullback.snd f₀ (lineBC k K)) y' ⟶ pullback f₀ y :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ u) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
        Category.assoc, hy'lb, Category.assoc])
  have hout : IsPullback (Ψ ≫ pullback.fst f₀ y) (pullback.snd (pullback.snd f₀ (lineBC k K)) y')
      f₀ (u ≫ y) := by
    rw [← hy'lb]
    have := (IsPullback.of_hasPullback (pullback.snd f₀ (lineBC k K)) y').paste_horiz
      (IsPullback.of_hasPullback f₀ (lineBC k K))
    have e : Ψ ≫ pullback.fst f₀ y = pullback.fst _ _ ≫ pullback.fst f₀ (lineBC k K) :=
      pullback.lift_fst _ _ _
    rw [e]; exact this
  have hsq : IsPullback Ψ (pullback.snd (pullback.snd f₀ (lineBC k K)) y') (pullback.snd f₀ y) u :=
    IsPullback.of_right hout
      (pullback.lift_snd (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ u) _)
      (IsPullback.of_hasPullback f₀ y)
  have hu : Surjective u := surjective_spec_field u
  have hΨ : Surjective Ψ :=
    MorphismProperty.of_isPullback (P := @Surjective) hsq.flip hu
  exact (hΨ.surj).connectedSpace Ψ.continuous

/-- **Zariski connectedness / Stein factorisation.**  Let `f₀ : X₀ ⟶ 𝔸¹_k` be proper and smooth of
relative dimension one over a nonempty open `Ω₀` (so flat with geometrically reduced fibres over
`Ω₀`), with connected geometric generic fibre.  By Stein factorisation `f₀|_{Ω₀}` factors as
`X₀|_{Ω₀} ⟶ Q ⟶ Ω₀` with `Q ⟶ Ω₀` finite étale (Stacks 0E0L) whose degree is locally constant on the
connected normal scheme `Ω₀` and equals `1` at the generic point; hence `Q = Ω₀` and all
geometric fibres are connected. -/
theorem connOver_of_generic (f₀ : X₀ ⟶ Line k) (hf₀ : IsProjectiveMorphism f₀)
    (Ω₀ : (Line k).Opens) (hΩ₀ : (Ω₀ : Set (Line k)).Nonempty) (hsm : SmoothOver 1 f₀ Ω₀)
    (hgen : ∀ (E : Type u) [Field E] (y : Spec (.of E) ⟶ Line k),
      (∀ x, y.base x = genericPoint (Line k)) →
        ConnectedSpace (pullback f₀ y : Scheme.{u})) :
    ConnOver f₀ Ω₀ :=
  connOver_of_generic_aux f₀ hf₀ Ω₀ hΩ₀ hsm hgen

end KLOS.Lsim

end
