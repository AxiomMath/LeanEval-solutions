module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadDescSpread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadDescRing
public import Mathlib.AlgebraicGeometry.Fiber

set_option maxSynthPendingDepth 3

/-!
# Spreading smoothness from the generic fibre (scheme form, self-contained)

Copies of `KLOS.Lsim.exists_open_smoothOfRelativeDimension_of_fiber_generic`,
`smoothOfRelativeDimension_fiber_descend` and `smoothRel_of_comp_mono` etc. from the `PencilModel`
files, with a minimal import closure (the `PencilModel` chain imports
`StacksDraft.AlgebraicGeometry.FiberCotangentIdentification.Kaehler`, which clashes with
`Neron.Defs` through `Ideal.qoutMapEquivTensorQout.eq_1`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

open TensorProduct KLOS.Lsim
namespace KLOS.Descent.E123

/-- `SmoothOfRelativeDimension n` is local at the source (explicit instance, needed without the
backward-compatibility defeq options). -/
instance isZariskiLocalAtSource_smoothRel (n : ℕ) :
    IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} n) :=
  HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{u} n)

/-- `SmoothOfRelativeDimension n` respects isomorphisms. -/
instance respectsIso_smoothRel (n : ℕ) :
    MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{u} n) :=
  (isZariskiLocalAtSource_smoothRel n).1

/-- Spec form of spreading out. -/
theorem exists_away_of_spec_fiber {n : ℕ} {A B : Type u} [CommRing A] [IsDomain A] [CommRing B]
    [Algebra A B] [Algebra.FinitePresentation A B]
    (h : SmoothOfRelativeDimension n ((Spec.map (CommRingCat.ofHom (algebraMap A B))).fiberToSpecResidueField
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A)))
    (q : Ideal B) [q.IsPrime] (hq : q.comap (algebraMap A B) = ⊥) :
    ∃ b : B, b ∉ q ∧ Algebra.IsStandardSmoothOfRelativeDimension n A (Localization.Away b) := by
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
  have hjs : j ≫ pullback.snd f (Y.fromSpecResidueField y) =
      pullback.snd (i ≫ f) (Y.fromSpecResidueField y) :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hjf : j ≫ pullback.fst f (Y.fromSpecResidueField y) =
      pullback.fst (i ≫ f) (Y.fromSpecResidueField y) ≫ i := pullback.lift_fst _ _ _
  have hj : IsPullback j (pullback.fst (i ≫ f) (Y.fromSpecResidueField y))
      (pullback.fst f (Y.fromSpecResidueField y)) i := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f (Y.fromSpecResidueField y)) ?_ ?_
      (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)).flip
    · rw [hjs]
      exact (IsPullback.of_hasPullback (i ≫ f) (Y.fromSpecResidueField y)).flip
    · exact hjf
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hj.flip ‹_›
  change SmoothOfRelativeDimension n (pullback.snd (i ≫ f) (Y.fromSpecResidueField y))
  have hs' : SmoothOfRelativeDimension n (pullback.snd f (Y.fromSpecResidueField y)) := hs
  rw [← hjs]
  exact IsZariskiLocalAtSource.comp hs' j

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
  haveI : (X.isoSpec.hom.base x).asIdeal.IsPrime := (X.isoSpec.hom.base x).isPrime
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


theorem smoothRel_of_comp_mono {n : ℕ} {T U Y : Scheme.{u}} (π : T ⟶ U) (ι : U ⟶ Y) [Mono ι]
    (h : SmoothOfRelativeDimension n (π ≫ ι)) : SmoothOfRelativeDimension n π := by
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange.{u} n
  have hpb : IsPullback (𝟙 T) π (π ≫ ι) ι := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @SmoothOfRelativeDimension n)
    hpb h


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

theorem fieldMap_faithfullyFlat {K L : Type u} [Field K] [Field L] (φ : K →+* L) :
    φ.FaithfullyFlat := by
  letI := φ.toAlgebra
  show Module.FaithfullyFlat K L
  infer_instance

/-- Descent of smoothness of relative dimension `n` of the fibre along the residue field extension
`κ(g y) ⟶ κ(y)`: the fibre of the base change `pr₂ : X ×_Z Y ⟶ Y` at `y` is the base change of the
fibre of `f` at `g y`. -/
theorem smoothOfRelativeDimension_fiber_descend {n : ℕ} {X Y Z : Scheme.{u}} (f : X ⟶ Z)
    (g : Y ⟶ Z) (y : Y) (y₀ : Z) (hy₀ : g.base y = y₀)
    (h : SmoothOfRelativeDimension n ((pullback.snd f g).fiberToSpecResidueField y)) :
    SmoothOfRelativeDimension n (f.fiberToSpecResidueField y₀) := by
  subst hy₀
  have hpb := isPullback_fiberToSpecResidueField_of_isPullback
    (IsPullback.of_hasPullback f g) y
  have hff := (flat_and_surjective_SpecMap_iff _).2 (fieldMap_faithfullyFlat (g.residueFieldMap y).hom)
  have hq : QuasiCompact (Spec.map (g.residueFieldMap y)) := inferInstance
  exact MorphismProperty.DescendsAlong.of_isPullback (P := @SmoothOfRelativeDimension n)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb.flip ⟨⟨hff.2, hff.1⟩, hq⟩ h


end KLOS.Descent.E123

end
