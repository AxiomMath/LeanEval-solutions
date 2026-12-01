module

public import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.GeometricFibresDirectImage
public import StacksFrontier.AlgebraicGeometry.Cube.GeometricallyIntegralProduct

set_option maxSynthPendingDepth 3

/-!
# The rigidity lemma (Mumford, *Abelian varieties* §4)

Let `k` be a field, `X` a proper geometrically integral `k`-scheme, `Y` a geometrically integral
`k`-scheme of finite type and `Z` a separated `k`-scheme.  A `k`-morphism `f : X ×ₖ Y ⟶ Z` which is
constant on `X ×ₖ {y₀}` (`y₀` a `k`-point) factors through the projection to `Y`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.AV.Rigidity

/-- A morphism `h : W ⟶ U` into an affine scheme factors through `q : W ⟶ V` as soon as
`q.appTop` is an isomorphism. -/
theorem exists_factor {W V U : Scheme.{u}} [IsAffine U] (q : W ⟶ V) [IsIso q.appTop]
    (h : W ⟶ U) : ∃ g : V ⟶ U, q ≫ g = h := by
  refine ⟨V.toSpecΓ ≫ Spec.map (h.appTop ≫ inv q.appTop) ≫ inv U.toSpecΓ, ?_⟩
  rw [← cancel_mono U.toSpecΓ]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp]
  simp [Scheme.toSpecΓ_naturality]

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))

/-- Global sections of a base change of a proper geometrically integral `X` over `k` are those of
the base: `Γ(V, 𝒪) ≅ Γ(X ×ₖ V, 𝒪)`. -/
theorem isIso_appTop_of_isPullback [IsProper a] [GeometricallyIntegral a]
    {W V : Scheme.{u}} {g' : W ⟶ X} {q : W ⟶ V} {g : V ⟶ Spec (.of k)}
    (hpb : IsPullback g' q a g) : IsIso q.appTop := by
  have hirr : GeometricallyIrreducible a := inferInstance
  have : GeometricallyConnected a := ⟨fun _ _ y Z fst snd h => by
    have := hirr.geometrically_irreducibleSpace y fst snd h
    infer_instance⟩
  have := (Stacks.AlgebraicGeometry.ProperFlatStructureSheaf.isIso_c_and_isIso_c_of_isPullback a).2
    hpb
  exact NatIso.isIso_app_of_isIso _ _

/-- Points of `X ×ₖ Y` over a `k`-rational point `sy t` of `Y` come from the section
`x ↦ (x, sy)`. -/
theorem exists_eq_lift_of_snd_eq (sy : Spec (.of k) ⟶ Y) (hsy : sy ≫ b = 𝟙 _)
    (t : Spec (.of k)) (p : ↑(pullback a b)) (hp : pullback.snd a b p = sy t) :
    ∃ x : X, p = pullback.lift (𝟙 X) (a ≫ sy) (by simp [hsy]) x := by
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := pullback.snd a b) (g := sy) p t hp
  have h1 : pullback.snd (pullback.snd a b) sy =
      pullback.fst (pullback.snd a b) sy ≫ pullback.fst a b ≫ a := by
    calc _ = pullback.snd (pullback.snd a b) sy ≫ sy ≫ b := by rw [hsy, Category.comp_id]
      _ = (pullback.snd (pullback.snd a b) sy ≫ sy) ≫ b := by rw [Category.assoc]
      _ = (pullback.fst (pullback.snd a b) sy ≫ pullback.snd a b) ≫ b := by
          rw [← pullback.condition]
      _ = _ := by rw [Category.assoc, pullback.condition (f := a) (g := b)]
  have key : pullback.fst (pullback.snd a b) sy =
      (pullback.fst (pullback.snd a b) sy ≫ pullback.fst a b) ≫
        pullback.lift (𝟙 X) (a ≫ sy) (by simp [hsy]) := by
    have hl1 : pullback.lift (𝟙 X) (a ≫ sy) (by simp [hsy]) ≫ pullback.fst a b = 𝟙 X :=
      pullback.lift_fst _ _ _
    have hl2 : pullback.lift (𝟙 X) (a ≫ sy) (by simp [hsy]) ≫ pullback.snd a b = a ≫ sy :=
      pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · simp [hl1]
    · rw [pullback.condition (f := pullback.snd a b) (g := sy), h1]; simp [hl2]
  refine ⟨(pullback.fst a b) ((pullback.fst (pullback.snd a b) sy) z), ?_⟩
  rw [← hz1]
  have := congrArg (fun φ => φ z) key
  simpa only [Scheme.Hom.comp_apply] using this

/-- The open neighbourhood of a rational point `y₀` over which `f` lands in `U`. -/
theorem exists_open_nbhd [UniversallyClosed a] {Z : Scheme.{u}} (f : pullback a b ⟶ Z)
    (U : Z.Opens) (y₀ : Y) (h : ∀ p, pullback.snd a b p = y₀ → f p ∈ U) :
    ∃ V : Y.Opens, y₀ ∈ V ∧ ∀ p, pullback.snd a b p ∈ V → f p ∈ U := by
  have hcl : IsClosed (pullback.snd a b '' (f ⁻¹' (U : Set Z)ᶜ)) :=
    (pullback.snd a b).isClosedMap _ ((isClosed_compl_iff.2 U.isOpen).preimage f.continuous)
  refine ⟨⟨_, hcl.isOpen_compl⟩, ?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact hp (h p rfl)
  · intro p hp
    by_contra hpU
    exact hp ⟨p, hpU, rfl⟩

variable {Z : Scheme.{u}} (c : Z ⟶ Spec (.of k))

theorem rigidity [IsProper a] [GeometricallyIntegral a] [GeometricallyIntegral b]
    [LocallyOfFiniteType b] [IsSeparated c] (f : pullback a b ⟶ Z)
    (hf : f ≫ c = pullback.fst a b ≫ a)
    (sx : Spec (.of k) ⟶ X) (sy : Spec (.of k) ⟶ Y) (sz : Spec (.of k) ⟶ Z)
    (hsx : sx ≫ a = 𝟙 _) (hsy : sy ≫ b = 𝟙 _) (hsz : sz ≫ c = 𝟙 _)
    (h : pullback.lift (𝟙 X) (a ≫ sy) (by simp [hsy]) ≫ f = a ≫ sz) :
    f = pullback.snd a b ≫ (pullback.lift (b ≫ sx) (𝟙 Y) (by simp [hsx]) ≫ f) := by
  obtain ⟨t⟩ : Nonempty (Spec (.of k)) := inferInstance
  haveI : Subsingleton (Spec (.of k)) := inferInstance
  obtain ⟨U, hUaff, hzU⟩ : ∃ U : Z.Opens, IsAffineOpen U ∧ sz t ∈ U := by
    obtain ⟨U, hU, hz, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := Z) (x := sz t) (U := ⊤) trivial
    exact ⟨U, hU, hz⟩
  have hfib : ∀ p, pullback.snd a b p = sy t → f p ∈ U := by
    intro p hp
    obtain ⟨x, rfl⟩ := exists_eq_lift_of_snd_eq a b sy hsy t p hp
    have := congrArg (fun φ => φ x) h
    simp only [Scheme.Hom.comp_apply] at this
    rw [this, Subsingleton.elim (a x) t]
    exact hzU
  obtain ⟨V, hyV, hV⟩ := exists_open_nbhd a b f U (sy t) hfib
  set p₂ := pullback.snd a b with hp₂
  set p₁ := pullback.fst a b with hp₁
  set G0 : Y ⟶ pullback a b := pullback.lift (b ≫ sx) (𝟙 Y) (by simp [hsx]) with hG0
  set W : (pullback a b).Opens := p₂ ⁻¹ᵁ V with hW
  set q : (W : Scheme) ⟶ (V : Scheme) := p₂ ∣_ V with hq
  have hpb : IsPullback (W.ι ≫ p₁) q a (V.ι ≫ b) :=
    (isPullback_morphismRestrict p₂ V).flip.paste_horiz (IsPullback.of_hasPullback a b)
  haveI : IsIso q.appTop := isIso_appTop_of_isPullback a hpb
  haveI : IsAffine (U : Scheme) := hUaff
  have hrange : Set.range (W.ι ≫ f) ⊆ Set.range U.ι := by
    rintro _ ⟨w, rfl⟩
    refine ⟨⟨f (W.ι w), hV _ w.2⟩, ?_⟩
    simp
  obtain ⟨jf, hjf⟩ : ∃ jf : (W : Scheme) ⟶ (U : Scheme), jf ≫ U.ι = W.ι ≫ f :=
    ⟨IsOpenImmersion.lift U.ι (W.ι ≫ f) hrange, IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨g, hg⟩ := exists_factor q jf
  set g' : (V : Scheme) ⟶ Z := g ≫ U.ι with hg'
  have hqg : q ≫ g' = W.ι ≫ f := by rw [hg', ← Category.assoc, hg, hjf]
  -- the section `V ⟶ W`
  have hG1 : G0 ≫ p₁ = b ≫ sx := pullback.lift_fst _ _ _
  have hG2 : G0 ≫ p₂ = 𝟙 Y := pullback.lift_snd _ _ _
  have hτ : V.ι ≫ G0 ≫ p₂ = V.ι := by rw [hG2, Category.comp_id]
  have hrange2 : Set.range (V.ι ≫ G0) ⊆ Set.range W.ι := by
    rintro _ ⟨v, rfl⟩
    refine ⟨⟨(V.ι ≫ G0) v, ?_⟩, rfl⟩
    show p₂ ((V.ι ≫ G0) v) ∈ V
    have := congrArg (fun φ => φ v) hτ
    simp only [Scheme.Hom.comp_apply] at this ⊢
    rw [this]
    exact v.2
  obtain ⟨σ, hσ⟩ : ∃ σ : (V : Scheme) ⟶ (W : Scheme), σ ≫ W.ι = V.ι ≫ G0 :=
    ⟨IsOpenImmersion.lift W.ι (V.ι ≫ G0) hrange2, IsOpenImmersion.lift_fac _ _ _⟩
  have hw : W.ι ≫ p₂ = q ≫ V.ι := (isPullback_morphismRestrict p₂ V).w.symm
  have hσq : σ ≫ q = 𝟙 _ := by
    rw [← cancel_mono V.ι, Category.assoc, ← hw, ← Category.assoc, hσ, Category.assoc, hτ,
      Category.id_comp]
  have hgG : g' = V.ι ≫ G0 ≫ f := by
    calc g' = σ ≫ q ≫ g' := by rw [← Category.assoc, hσq, Category.id_comp]
      _ = σ ≫ W.ι ≫ f := by rw [hqg]
      _ = _ := by rw [← Category.assoc, hσ, Category.assoc]
  have hjG : W.ι ≫ f = W.ι ≫ p₂ ≫ G0 ≫ f := by
    rw [← hqg, hgG, ← Category.assoc, ← Category.assoc, ← hw]
    simp only [Category.assoc]
  -- density of `W`
  haveI : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton b
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  haveI : IsIntegral (pullback a b) := inferInstance
  haveI : IsDominant W.ι := by
    refine ⟨?_⟩
    unfold DenseRange
    rw [Scheme.Opens.range_ι]
    refine (W.isOpen).dense ⟨pullback.lift (𝟙 X) (a ≫ sy) (by simp [hsy]) (sx t), ?_⟩
    show p₂ _ ∈ V
    have hl2 : pullback.lift (𝟙 X) (a ≫ sy) (by simp [hsy]) ≫ p₂ = a ≫ sy :=
      pullback.lift_snd _ _ _
    have := congrArg (fun φ => φ (sx t)) hl2
    simp only [Scheme.Hom.comp_apply] at this ⊢
    rw [this]
    have : a (sx t) = t := Subsingleton.elim _ _
    rw [this]
    exact hyV
  have hGc : G0 ≫ f ≫ c = b := by
    rw [hf, ← Category.assoc, hG1, Category.assoc, hsx, Category.comp_id]
  refine ext_of_isDominant_of_isSeparated c ?_ W.ι hjG
  rw [Category.assoc, Category.assoc, hGc, hf]
  exact pullback.condition

open MonoidalCategory CartesianMonoidalCategory

/-- The rigidity lemma in `Over (Spec k)`. -/
theorem rigidity_over {X Y Z : Over (Spec (.of k))} [IsProper X.hom] [GeometricallyIntegral X.hom]
    [GeometricallyIntegral Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Z.hom]
    (x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X) (y₀ : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (z₀ : 𝟙_ (Over (Spec (.of k))) ⟶ Z) (f : X ⊗ Y ⟶ Z)
    (h : lift (𝟙 X) (toUnit X ≫ y₀) ≫ f = toUnit X ≫ z₀) :
    f = snd X Y ≫ (lift (toUnit Y ≫ x₀) (𝟙 Y) ≫ f) := by
  have hx : x₀.left ≫ X.hom = 𝟙 _ := by simpa using Over.w x₀
  have hy : y₀.left ≫ Y.hom = 𝟙 _ := by simpa using Over.w y₀
  have hz : z₀.left ≫ Z.hom = 𝟙 _ := by simpa using Over.w z₀
  have key := rigidity X.hom Y.hom Z.hom f.left (by simpa using Over.w f) x₀.left y₀.left z₀.left
    hx hy hz (by
      have := congrArg Over.Hom.left h
      convert this using 1
      · rw [Over.comp_left]; rfl
      · rw [Over.comp_left]; rfl)
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left]
  exact key

end KLOS.AV.Rigidity

end
