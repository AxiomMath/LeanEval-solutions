module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph

set_option maxSynthPendingDepth 3

/-!
# Helpers for `RatioData.iso`: the generic fibre of the graph closure over `U = X ∖ B`

A purely formal assembly lemma (`isIso_restrict_of_graph_eq`): let `Z ⊆ X_S` be a monomorphism
`ιZ : Zs ⟶ X ×_k S`, `e : S ⟶ ℙᵐ_k` a point over `ρ : S ⟶ Spec k`, `F = X' ×_{ℙᵐ} S` and
`π : F ⟶ Zs` a lift of `F ⟶ X_S`.  If every `S`-point `(a, b)` of `Zs` lying over `U = X ∖ B`
satisfies `φ_U ∘ a = e ∘ b`, then `π` is an isomorphism over `Zs ∖ B_S`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.GC

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L]
  {m : ℕ} {σ : Fin (m + 1) → Γ(L, ⊤)}
  {X' : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}

/-- The section `r : U ⟶ X'` of `p` over `U = X ∖ B` given by the inverse of `p ∣_ U`. -/
abbrev graphSection (hG : IsGraphClosure σ f X' p q) : (baseFreeOpen σ : Scheme.{u}) ⟶ X' :=
  haveI := hG.isIso_over
  inv (p ∣_ baseFreeOpen σ) ≫ (p ⁻¹ᵁ baseFreeOpen σ).ι

theorem graphSection_comp_p (hG : IsGraphClosure σ f X' p q) :
    graphSection hG ≫ p = (baseFreeOpen σ).ι := by
  haveI := hG.isIso_over
  unfold graphSection
  rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]

theorem graphSection_comp_q (hG : IsGraphClosure σ f X' p q) :
    graphSection hG ≫ q = graphMap σ f := by
  haveI := hG.isIso_over
  unfold graphSection
  rw [Category.assoc]
  exact hG.compat

/-- Any `w : W ⟶ X'` whose image under `p` lies over `U` is `y ≫ r`. -/
theorem eq_comp_graphSection (hG : IsGraphClosure σ f X' p q) {W : Scheme.{u}} (w : W ⟶ X')
    (y : W ⟶ (baseFreeOpen σ : Scheme.{u})) (h : w ≫ p = y ≫ (baseFreeOpen σ).ι) :
    w = y ≫ graphSection hG := by
  haveI := hG.isIso_over
  have hr : Set.range w ⊆ Set.range (p ⁻¹ᵁ baseFreeOpen σ).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show p (w x) ∈ baseFreeOpen σ
    have : p (w x) = (baseFreeOpen σ).ι (y x) := by
      rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
    rw [this]
    exact (y x).2
  set w' := IsOpenImmersion.lift (p ⁻¹ᵁ baseFreeOpen σ).ι w hr with hw'
  have hw'j : w' ≫ (p ⁻¹ᵁ baseFreeOpen σ).ι = w := IsOpenImmersion.lift_fac _ _ hr
  have : w' ≫ (p ∣_ baseFreeOpen σ) = y := by
    rw [← cancel_mono (baseFreeOpen σ).ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      hw'j, h]
  have hw'' : w' = y ≫ inv (p ∣_ baseFreeOpen σ) := by
    rw [← this]; simp
  rw [← hw'j, hw'', Category.assoc]


section Assembly

variable (hG : IsGraphClosure σ f X' p q) {S : Scheme.{u}} (e : S ⟶ projectiveSpaceOver m (Spec (.of k)))
  (ρ : S ⟶ Spec (.of k)) (he : e ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = ρ)

/-- The morphism `X' ×_{ℙᵐ} S ⟶ X ×_k S`. -/
def graphFibreToBC : pullback q e ⟶ pullback f ρ :=
  pullback.lift (pullback.fst q e ≫ p) (pullback.snd q e) (by
    rw [Category.assoc, ← hG.over_k, ← Category.assoc, pullback.condition, Category.assoc, he])

/-- **Assembly of the isomorphism of the generic fibre with `Z` off the base locus.** -/
theorem isIso_restrict_of_graph_eq {Zs : Scheme.{u}} (ιZ : Zs ⟶ pullback f ρ) (hmono : Mono ιZ)
    (π : pullback q e ⟶ Zs) (hπ : π ≫ ιZ = graphFibreToBC hG e ρ he)
    (H : ∀ (T : Scheme.{u}) (a : T ⟶ (baseFreeOpen σ : Scheme.{u})) (b : T ⟶ S)
      (hab : (a ≫ (baseFreeOpen σ).ι) ≫ f = b ≫ ρ),
      (∃ g : T ⟶ Zs, g ≫ ιZ = pullback.lift (a ≫ (baseFreeOpen σ).ι) b hab) →
        a ≫ graphMap σ f = b ≫ e) :
    IsIso (π ∣_ ((ιZ ≫ pullback.fst f ρ) ⁻¹ᵁ baseFreeOpen σ)) := by
  haveI := hG.isIso_over
  haveI := hmono
  set V : Zs.Opens := (ιZ ≫ pullback.fst f ρ) ⁻¹ᵁ baseFreeOpen σ with hV
  have ha0 : Set.range (V.ι ≫ ιZ ≫ pullback.fst f ρ) ⊆ Set.range (baseFreeOpen σ).ι := by
    rintro _ ⟨v, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact v.2
  set a : (V : Scheme.{u}) ⟶ (baseFreeOpen σ : Scheme.{u}) :=
    IsOpenImmersion.lift (baseFreeOpen σ).ι (V.ι ≫ ιZ ≫ pullback.fst f ρ) ha0 with ha
  have haf : a ≫ (baseFreeOpen σ).ι = V.ι ≫ ιZ ≫ pullback.fst f ρ := IsOpenImmersion.lift_fac _ _ ha0
  set b : (V : Scheme.{u}) ⟶ S := V.ι ≫ ιZ ≫ pullback.snd f ρ with hb
  have hab : (a ≫ (baseFreeOpen σ).ι) ≫ f = b ≫ ρ := by
    rw [haf, hb]
    simp only [Category.assoc]
    rw [pullback.condition]
  have hlift : V.ι ≫ ιZ = pullback.lift (a ≫ (baseFreeOpen σ).ι) b hab := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, haf, Category.assoc]
    · rw [pullback.lift_snd, hb, Category.assoc]
  have hH := H V a b hab ⟨V.ι, hlift⟩
  -- the inverse
  have hc : (a ≫ graphSection hG) ≫ q = b ≫ e := by
    rw [Category.assoc, graphSection_comp_q, hH]
  set gF : (V : Scheme.{u}) ⟶ pullback q e := pullback.lift (a ≫ graphSection hG) b hc with hgF
  have hgFπ : gF ≫ π = V.ι := by
    rw [← cancel_mono ιZ, Category.assoc, hπ, hlift]
    apply pullback.hom_ext
    · rw [Category.assoc, graphFibreToBC, pullback.lift_fst, ← Category.assoc, hgF,
        pullback.lift_fst, Category.assoc, graphSection_comp_p, pullback.lift_fst, haf]
    · rw [Category.assoc, graphFibreToBC, pullback.lift_snd, hgF, pullback.lift_snd,
        pullback.lift_snd]
  have hrange : Set.range gF ⊆ Set.range (π ⁻¹ᵁ V).ι := by
    rintro _ ⟨v, rfl⟩
    rw [Scheme.Opens.range_ι]
    show π (gF v) ∈ V
    have : π (gF v) = V.ι v := by
      rw [← Scheme.Hom.comp_apply, hgFπ]
    rw [this]
    exact v.2
  set σ' : (V : Scheme.{u}) ⟶ (π ⁻¹ᵁ V : Scheme.{u}) := IsOpenImmersion.lift (π ⁻¹ᵁ V).ι gF hrange
  have hσ' : σ' ≫ (π ⁻¹ᵁ V).ι = gF := IsOpenImmersion.lift_fac _ _ hrange
  refine ⟨⟨σ', ?_, ?_⟩⟩
  · -- π∣V ≫ σ' = 𝟙
    rw [← cancel_mono (π ⁻¹ᵁ V).ι, Category.assoc, hσ', Category.id_comp]
    have h1 : (π ∣_ V) ≫ V.ι = (π ⁻¹ᵁ V).ι ≫ π := morphismRestrict_ι π V
    have hfp : pullback.fst q e ≫ p = π ≫ ιZ ≫ pullback.fst f ρ := by
      rw [← Category.assoc, hπ, graphFibreToBC, pullback.lift_fst]
    have hsnd : pullback.snd q e = π ≫ ιZ ≫ pullback.snd f ρ := by
      rw [← Category.assoc, hπ, graphFibreToBC, pullback.lift_snd]
    apply pullback.hom_ext
    · rw [Category.assoc, hgF, pullback.lift_fst]
      rw [← Category.assoc]
      refine (eq_comp_graphSection hG _ _ ?_).symm
      rw [Category.assoc, hfp, ← Category.assoc (π ⁻¹ᵁ V).ι π, ← h1, Category.assoc,
        Category.assoc, haf]
    · rw [Category.assoc, hgF, pullback.lift_snd, hb, hsnd, ← Category.assoc (π ⁻¹ᵁ V).ι π, ← h1]
      simp only [Category.assoc]
  · rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hσ', hgFπ,
      Category.id_comp]

end Assembly

end KLOS.Ji.GC

end
