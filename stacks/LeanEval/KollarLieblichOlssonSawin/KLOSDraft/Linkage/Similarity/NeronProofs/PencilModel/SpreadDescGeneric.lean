module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadWire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadDescSpread
public import Mathlib.AlgebraicGeometry.Fiber

set_option maxSynthPendingDepth 3

/-!
# Generic point of `𝔸¹` and spreading out from the generic fibre (scheme form)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

open TensorProduct
namespace KLOS.Lsim

/-- The base change map `𝔸¹_K ⟶ 𝔸¹_k` sends the generic point to the generic point. -/
theorem lineBC_genericPoint (k K : Type u) [Field k] [Field K] [Algebra k K] :
    (lineBC k K).base (genericPoint (Line K)) = genericPoint (Line k) := by
  have hs : Function.Surjective (KLOS.Descent.specExt k K).base := by
    intro y
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstance
    exact ⟨x, Subsingleton.elim (α := Spec (CommRingCat.of k)) _ _⟩
  have hsurj : Surjective (lineBC k K) :=
    MorphismProperty.of_isPullback (P := @Surjective) (lineBC_isPullback k K).flip ⟨hs⟩
  have hg : IsGenericPoint ((lineBC k K).base (genericPoint (Line K))) Set.univ := by
    unfold IsGenericPoint
    apply Set.eq_univ_of_univ_subset
    have h1 : (lineBC k K).base '' closure {genericPoint (Line K)} ⊆
        closure ((lineBC k K).base '' {genericPoint (Line K)}) :=
      image_closure_subset_closure_image (lineBC k K).base.hom.continuous
    rw [genericPoint_spec (Line K) |>.def, Set.image_univ_of_surjective hsurj.surj] at h1
    simpa using h1
  exact hg.eq (genericPoint_spec _)

/-- `SmoothOfRelativeDimension n` is local at the source (instance search does not find this
automatically, as the ring-hom property `Q` is not an `outParam`). -/
instance isZariskiLocalAtSource_smoothOfRelativeDimension (n : ℕ) :
    IsZariskiLocalAtSource (@SmoothOfRelativeDimension n) :=
  HasRingHomProperty.instIsZariskiLocalAtSource
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))

/-- Spec form of spreading out. -/
theorem exists_away_of_spec_fiber {n : ℕ} {A B : Type u} [CommRing A] [IsDomain A] [CommRing B]
    [Algebra A B] [Algebra.FinitePresentation A B]
    (h : SmoothOfRelativeDimension n ((Spec.map (CommRingCat.ofHom (algebraMap A B))).fiberToSpecResidueField
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A)))
    (q : Ideal B) [q.IsPrime] (hq : q.comap (algebraMap A B) = ⊥) :
    ∃ b : B, b ∉ q ∧ Algebra.IsStandardSmoothOfRelativeDimension n A (Localization.Away b) := by
  haveI := (smoothOfRelativeDimension_isStableUnderBaseChange n).respectsIso
  have h2 := (MorphismProperty.arrow_mk_iso_iff (@SmoothOfRelativeDimension n)
    (Spec.fiberToSpecResidueFieldIso A B ⟨⊥, Ideal.isPrime_bot⟩)).mp h
  have h3 := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).mp h2
  exact exists_isStandardSmoothOfRelativeDimension_away_of_fiber (F := (⊥ : Ideal A).ResidueField)
    n h3 q hq

theorem smooth_fiber_of_isPullback {n : ℕ} {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (y' : Y) (y : Z)
    (hy : g.base y' = y)
    (hs : SmoothOfRelativeDimension n (f.fiberToSpecResidueField y)) :
    SmoothOfRelativeDimension n (snd.fiberToSpecResidueField y') := by
  subst hy
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange n
  exact MorphismProperty.of_isPullback (isPullback_fiberToSpecResidueField_of_isPullback h y') hs

theorem smooth_fiber_comp_openImmersion {n : ℕ} {V X Y : Scheme.{u}} (i : V ⟶ X)
    [IsOpenImmersion i] (f : X ⟶ Y) (y : Y)
    (hs : SmoothOfRelativeDimension n (f.fiberToSpecResidueField y)) :
    SmoothOfRelativeDimension n ((i ≫ f).fiberToSpecResidueField y) := by
  let j : pullback (i ≫ f) (Y.fromSpecResidueField y) ⟶ pullback f (Y.fromSpecResidueField y) :=
    pullback.map (i ≫ f) (Y.fromSpecResidueField y) f (Y.fromSpecResidueField y) i (𝟙 _) (𝟙 _)
      (by simp) (by simp)
  have hj : IsPullback j (pullback.fst (i ≫ f) (Y.fromSpecResidueField y))
      (pullback.fst f (Y.fromSpecResidueField y)) i := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f (Y.fromSpecResidueField y)) ?_ ?_
      (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)).flip
    · have : j ≫ pullback.snd f (Y.fromSpecResidueField y) =
          pullback.snd (i ≫ f) (Y.fromSpecResidueField y) :=
          pullback.lift_snd _ _ _
      rw [this]
      exact (IsPullback.of_hasPullback (i ≫ f) (Y.fromSpecResidueField y)).flip
    · exact pullback.lift_fst _ _ _
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hj.flip ‹_›
  have hc : j ≫ f.fiberToSpecResidueField y = (i ≫ f).fiberToSpecResidueField y := by
    simp [j, Scheme.Hom.fiberToSpecResidueField]
  rw [← hc]
  let j' : (i ≫ f).fiber y ⟶ f.fiber y := j
  haveI : IsOpenImmersion j' := this
  exact IsZariskiLocalAtSource.comp hs j'

theorem exists_basicOpen_smooth_of_affine {n : ℕ} {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    [IsIntegral Y] (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    (h : SmoothOfRelativeDimension n (f.fiberToSpecResidueField (genericPoint Y)))
    (x : X) (hx : f.base x = genericPoint Y) :
    ∃ b : Γ(X, ⊤), x ∈ X.basicOpen b ∧ SmoothOfRelativeDimension n ((X.basicOpen b).ι ≫ f) := by
  letI : Algebra Γ(Y, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  haveI : IsDomain Γ(Y, ⊤) := inferInstance
  haveI : Algebra.FinitePresentation Γ(Y, ⊤) Γ(X, ⊤) := by
    exact HasRingHomProperty.appTop @LocallyOfFinitePresentation f ‹_›
  have hnat := Scheme.isoSpec_hom_naturality f
  have hsq : IsPullback X.isoSpec.inv (Spec.map f.appTop) f Y.isoSpec.inv := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hnat.symm
  have hη' : Y.isoSpec.hom.base (genericPoint Y) =
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(Y, ⊤)) := by
    have := genericPoint_eq_of_isOpenImmersion Y.isoSpec.hom
    rw [this, genericPoint_eq_bot_of_affine]
    rfl
  have hη : Y.isoSpec.inv.base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(Y, ⊤)) =
      genericPoint Y := by
    rw [← hη', ← Scheme.Hom.comp_apply]
    simp
  have h1 := smooth_fiber_of_isPullback hsq ⟨⊥, Ideal.isPrime_bot⟩ _ hη h
  have hq : (X.isoSpec.hom.base x).asIdeal.comap (algebraMap Γ(Y, ⊤) Γ(X, ⊤)) = ⊥ := by
    have h2 : (Spec.map f.appTop).base (X.isoSpec.hom.base x) =
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(Y, ⊤)) := by
      rw [← hη', ← hx, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hnat]
    exact congrArg PrimeSpectrum.asIdeal h2
  obtain ⟨b, hb, hb2⟩ := exists_away_of_spec_fiber (A := Γ(Y, ⊤)) (B := Γ(X, ⊤)) h1
    (X.isoSpec.hom.base x).asIdeal hq
  refine ⟨b, ?_, ?_⟩
  · rw [← Scheme.map_PrimeSpectrum_basicOpen_of_affine]
    exact hb
  haveI : IsAffine (X.basicOpen b) := (isAffineOpen_top X).basicOpen b
  rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n),
    Scheme.Hom.comp_appTop]
  apply RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n))
  have hloc : IsLocalization.Away b Γ(X.basicOpen b, ⊤) := inferInstance
  let e : Localization.Away b ≃ₐ[Γ(X, ⊤)] Γ(X.basicOpen b, ⊤) :=
    IsLocalization.algEquiv (Submonoid.powers b) _ _
  have hfac : (f.appTop ≫ (X.basicOpen b).ι.appTop).hom =
      (e.toRingEquiv.toRingHom).comp (algebraMap Γ(Y, ⊤) (Localization.Away b)) := by
    ext a
    simp only [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.toRingEquiv_eq_coe]
    rw [IsScalarTower.algebraMap_apply Γ(Y, ⊤) Γ(X, ⊤) (Localization.Away b)]
    exact (e.commutes _).symm
  rw [hfac]
  exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)).left _ _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mpr hb2)

/-- **Spreading out from the generic fibre** (scheme form). -/
theorem exists_open_smoothOfRelativeDimension_of_fiber_generic {n : ℕ} {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFinitePresentation f] [IsAffine Y] [IsIntegral Y]
    (h : SmoothOfRelativeDimension n (f.fiberToSpecResidueField (genericPoint Y)))
    (x : X) (hx : f.base x = genericPoint Y) :
    ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  haveI := (smoothOfRelativeDimension_isStableUnderBaseChange n).respectsIso
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  haveI : IsAffine U := hU
  have hg := smooth_fiber_comp_openImmersion (Scheme.Opens.ι U) f (genericPoint Y) h
  obtain ⟨b, hb, hsm⟩ := exists_basicOpen_smooth_of_affine (Scheme.Opens.ι U ≫ f) hg ⟨x, hxU⟩ hx
  let j := Scheme.Opens.ι (Scheme.basicOpen (Scheme.Opens.toScheme U) b) ≫ Scheme.Opens.ι U
  refine ⟨j.opensRange, ⟨⟨⟨x, hxU⟩, hb⟩, rfl⟩, ?_⟩
  rw [← Scheme.Hom.isoOpensRange_inv_comp j, Category.assoc,
    (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension n) _ _)]
  simpa [j] using hsm

end KLOS.Lsim

end
