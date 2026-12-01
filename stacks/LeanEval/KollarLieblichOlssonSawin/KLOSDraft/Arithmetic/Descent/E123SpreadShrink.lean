module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadShrinkCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSteinGeneral
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs
public import StacksFrontier.RingTheory.Nagata.Defs
public import StacksFrontier.RingTheory.NormalCrossingsChart.NagataNormalShrink
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalTFAE

set_option maxSynthPendingDepth 3

/-!
# Shrinking the base: smoothness and geometric connectedness (generic helpers)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron

universe u

namespace KLOS.Descent.E123

/-- **Smoothness spreads from the generic fibre** (proper, finitely presented, over a domain): if the
fibre over the generic point is smooth of relative dimension `n`, then after inverting some
`t ≠ 0` the base change is smooth of relative dimension `n`. -/
theorem exists_ne_zero_smoothOfRelativeDimension_pullback {A : Type u} [CommRing A] [IsDomain A]
    {T : Scheme.{u}} (π : T ⟶ Spec (.of A)) [IsProper π] [LocallyOfFinitePresentation π] (n : ℕ)
    (h : SmoothOfRelativeDimension n
      (π.fiberToSpecResidueField (genericPoint (Spec (.of A))))) (s : A) (hs : s ≠ 0) :
    ∃ t : A, t ≠ 0 ∧ s ∣ t ∧ SmoothOfRelativeDimension n
      (pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t))))) := by
  let O : T.Opens := ⨆ V : {V : T.Opens // SmoothOfRelativeDimension n (V.ι ≫ π)}, V.1
  let Z : Set (Spec (.of A)) := π.base '' (O : Set T)ᶜ
  have hZ : IsClosed Z := π.isClosedMap _ O.isOpen.isClosed_compl
  have hη : genericPoint (Spec (.of A)) ∉ Z := by
    rintro ⟨x, hxO, hx⟩
    obtain ⟨V, hxV, hV⟩ := exists_open_smoothOfRelativeDimension_of_fiber_generic π h x hx
    exact hxO (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩)
  rw [genericPoint_eq_bot_of_affine] at hη
  obtain ⟨_, ⟨t₁, rfl⟩, hbt, hsub₁⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show (⊥ : PrimeSpectrum A) ∈ Zᶜ from hη) hZ.isOpen_compl
  have ht₁ : t₁ ≠ 0 := by
    rintro rfl
    exact hbt (by simp)
  set t := t₁ * s with htdef
  have hsub : ((PrimeSpectrum.basicOpen t : Set (PrimeSpectrum A))) ⊆ Zᶜ := by
    intro p hp
    apply hsub₁
    intro h1
    exact hp (p.asIdeal.mul_mem_right s h1)
  have ht : t ≠ 0 := mul_ne_zero ht₁ hs
  refine ⟨t, ht, dvd_mul_left s t₁, ?_⟩
  have hO : SmoothOfRelativeDimension n (O.ι ≫ π) := by
    refine smoothOfRelativeDimension_restrict_of_forall π O fun x hx => ?_
    obtain ⟨⟨V, hV⟩, hxV⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨V, hxV, hV⟩
  set j := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t))) with hj
  haveI : IsOpenImmersion j := inferInstance
  have hrange : ∀ p, j.base p ∈ (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum A)) := by
    intro p
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away t) t]
    exact ⟨p, rfl⟩
  have hfst : Set.range (pullback.fst π j).base ⊆ (O : Set T) := by
    rintro _ ⟨p, rfl⟩
    by_contra hp
    have h1 : π.base ((pullback.fst π j).base p) ∈ Z := ⟨_, hp, rfl⟩
    have h2 : π.base ((pullback.fst π j).base p) = j.base ((pullback.snd π j).base p) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
    exact hsub (h2 ▸ hrange _) h1
  have hlift : IsOpenImmersion.lift O.ι (pullback.fst π j) (by simpa using hfst) ≫ O.ι
      = pullback.fst π j := IsOpenImmersion.lift_fac _ _ _
  refine smoothRel_of_comp_mono _ j ?_
  rw [← pullback.condition, ← hlift, Category.assoc]
  exact IsZariskiLocalAtSource.comp hO _


/-- If every local ring of `A` at a prime avoiding `t ≠ 0` is integrally closed (and `A` is a
domain), then `A_t` is integrally closed. -/
theorem isIntegrallyClosed_away_of_localizations {A : Type u} [CommRing A] [IsDomain A] {t : A}
    (ht : t ≠ 0)
    (hN : ∀ (𝔮 : Ideal A) [𝔮.IsPrime], t ∉ 𝔮 → IsIntegrallyClosed (Localization.AtPrime 𝔮)) :
    IsIntegrallyClosed (Localization.Away t) := by
  haveI : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hp => ?_
  have htp : t ∉ p.comap (algebraMap A (Localization.Away t)) := by
    intro h
    exact hp.ne_top (p.eq_top_of_isUnit_mem h (IsLocalization.Away.algebraMap_isUnit t))
  haveI : (p.comap (algebraMap A (Localization.Away t))).IsPrime := Ideal.comap_isPrime _ _
  haveI := hN _ htp
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv (p.comap (algebraMap A (Localization.Away t))).primeCompl
      (Localization.AtPrime (p.comap (algebraMap A (Localization.Away t))))
      (Localization.AtPrime p)).toRingEquiv

/-- **Normal locus (Nagata).**  For a Nagata domain `A` there is `t₂ ≠ 0` such that `Spec A_t` is
normal for every `t ≠ 0` divisible by `t₂`. -/
theorem exists_ne_zero_isNormal_away (A : Type u) [CommRing A] [IsDomain A] [IsNagataRing A] :
    ∃ t₂ : A, t₂ ≠ 0 ∧ ∀ t : A, t₂ ∣ t → t ≠ 0 → IsNormal (Spec (.of (Localization.Away t))) := by
  have hred : ∀ (𝔮 : Ideal A) [𝔮.IsPrime], IsReduced (Localization.AtPrime 𝔮) := by
    intro 𝔮 _
    haveI : IsDomain (Localization.AtPrime 𝔮) :=
      IsLocalization.isDomain_localization 𝔮.primeCompl_le_nonZeroDivisors
    infer_instance
  haveI : IsFractionRing A (Localization.AtPrime (⊥ : Ideal A)) := by
    simpa [Ideal.primeCompl_bot] using
      Localization.isLocalization (M := (⊥ : Ideal A).primeCompl)
  obtain ⟨t₂, ht₂, hall⟩ := exists_notMem_forall_isDomain_and_isIntegrallyClosed_of_isNagataRing
    ‹IsNagataRing A› hred (𝔭 := ⊥)
    (IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors _))
    (IsIntegrallyClosed.of_equiv (IsFractionRing.algEquiv A
      (Localization.AtPrime (⊥ : Ideal A)) (FractionRing A)).symm.toRingEquiv)
  refine ⟨t₂, fun h => ht₂ (by simp [h]), fun t hdvd ht => ?_⟩
  rw [isNormal_spec_iff]
  haveI : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  haveI := isIntegrallyClosed_away_of_localizations ht fun 𝔮 _ h𝔮 =>
    (hall 𝔮 (fun h => h𝔮 (by obtain ⟨c, hc⟩ := hdvd; rw [hc]; exact 𝔮.mul_mem_right c h))).2
  exact IsNormalRing.of_isIntegrallyClosed _

/-- Geometric connectedness of a proper smooth morphism to a normal integral scheme, from
connectedness of the pullbacks along generic field points. -/
theorem geometricallyConnected_of_generic {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Smooth f]
    [IsIntegral S] [IsNormal S]
    (hgen : ∀ (E : Type u) [Field E] (y : Spec (.of E) ⟶ S),
      (∀ x, y.base x = genericPoint S) → ConnectedSpace (pullback f y : Scheme.{u})) :
    GeometricallyConnected f := by
  apply KLOS.Lsim.geometricallyConnected_of_smooth_of_proper
  rw [GeometricallyConnected.eq_geometrically,
    geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K _ y
  set q := S.fromSpecResidueField (genericPoint S) with hq
  have s1 : IsPullback (pullback.fst (f.fiberToSpecResidueField (genericPoint S)) y)
      (pullback.snd (f.fiberToSpecResidueField (genericPoint S)) y) _ y := .of_hasPullback _ _
  have s2 : IsPullback (pullback.fst f q) (f.fiberToSpecResidueField (genericPoint S)) f q :=
    .of_hasPullback _ _
  have s3 := s1.paste_horiz s2
  have hy : ∀ x, (y ≫ q).base x = genericPoint S := by
    intro x
    show q (y x) = _
    rw [hq, Scheme.fromSpecResidueField_apply]
  exact (s3.isoPullback.hom.homeomorph.connectedSpace_iff).mpr (hgen K (y ≫ q) hy)

/-- `GeometricallyConnected` gives `GeomConnectedFibres`. -/
theorem geomConnectedFibres_of_geometricallyConnected {X S : Scheme.{u}} (f : X ⟶ S)
    [hf : GeometricallyConnected f] : GeomConnectedFibres f := by
  intro L _ y
  exact hf.geometrically_connectedSpace y (pullback.fst f y) (pullback.snd f y)
    (IsPullback.of_hasPullback f y)

/-- Connectedness of the pullback of a model along a generic field point, from geometric
connectedness of the generic fibre. -/
theorem connected_pullback_of_generic {A K' : Type u} [CommRing A] [IsDomain A] [Field K']
    [Algebra A K'] [IsFractionRing A K'] {P C : Scheme.{u}} (f' : P ⟶ Spec (.of A))
    (f : C ⟶ Spec (.of K')) [hf : GeometricallyConnected f]
    (a : C ⟶ P) (sq : IsPullback a f f' (Spec.map (CommRingCat.ofHom (algebraMap A K'))))
    (E : Type u) [Field E] (y : Spec (.of E) ⟶ Spec (.of A))
    (hy : ∀ x, y.base x = genericPoint (Spec (.of A))) :
    ConnectedSpace (pullback f' y : Scheme.{u}) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  have hinj : Function.Injective φ.hom := by
    have h0 := hy ⟨⊥, Ideal.isPrime_bot⟩
    rw [genericPoint_eq_bot_of_affine] at h0
    have h1 : Ideal.comap φ.hom ⊥ = ⊥ := congrArg PrimeSpectrum.asIdeal h0
    exact (RingHom.injective_iff_ker_eq_bot _).2 (by rw [RingHom.ker_eq_comap_bot]; exact h1)
  letI : Algebra A E := φ.hom.toAlgebra
  have hinj' : Function.Injective (algebraMap A E) := hinj
  let ψ : K' →+* E := IsFractionRing.lift hinj'
  let y' : Spec (.of E) ⟶ Spec (.of K') := Spec.map (CommRingCat.ofHom ψ)
  have hcomp : Spec.map φ = y' ≫ Spec.map (CommRingCat.ofHom (algebraMap A K')) := by
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (IsFractionRing.lift_algebraMap hinj' x).symm
  rw [hcomp]
  have s := (IsPullback.of_hasPullback f y').paste_horiz sq
  refine (s.isoPullback.hom.homeomorph.connectedSpace_iff).mp ?_
  exact hf.geometrically_connectedSpace y' (pullback.fst f y') (pullback.snd f y')
    (IsPullback.of_hasPullback f y')

/-- **Shrinking a proper model over a Nagata domain.**  Let `A` be a Nagata domain with fraction field
`K'` and `π : T ⟶ Spec A` proper whose generic fibre `C = T_{K'}` is smooth of relative dimension
`n` and geometrically connected.  Then after inverting some `t ≠ 0`, `π` is smooth of relative
dimension `n` with geometrically connected fibres. -/
theorem exists_away_smoothRel_geomConnected (A : Type u) [CommRing A] [IsDomain A] [IsNagataRing A]
    (K' : Type u) [Field K'] [Algebra A K'] [IsFractionRing A K'] (n : ℕ)
    (C : Scheme.{u}) (f : C ⟶ Spec (.of K')) [SmoothOfRelativeDimension n f]
    [GeometricallyConnected f]
    (T : Scheme.{u}) (π : T ⟶ Spec (.of A)) [IsProper π]
    (e : pullback π (Spec.map (CommRingCat.ofHom (algebraMap A K'))) ≅ C)
    (he : e.hom ≫ f = pullback.snd _ _) :
    ∃ (t : A) (_ : t ≠ 0),
      SmoothOfRelativeDimension n
        (pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t))))) ∧
      GeomConnectedFibres
        (pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t))))) := by
  haveI : LocallyOfFinitePresentation π := inferInstance
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange.{u} n
  let g0 := Spec.map (CommRingCat.ofHom (algebraMap A K'))
  have hsnd : SmoothOfRelativeDimension n (pullback.snd π g0) := by
    rw [← he]
    exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension n) e.hom f).2
      inferInstance
  obtain ⟨y⟩ : Nonempty (Spec (.of K')) := inferInstance
  have hfib : SmoothOfRelativeDimension n
      ((pullback.snd π g0).fiberToSpecResidueField y) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @SmoothOfRelativeDimension n)
      (IsPullback.of_hasPullback (pullback.snd π g0) ((Spec (.of K')).fromSpecResidueField y)) hsnd
  have hy0 : g0.base y = genericPoint (Spec (.of A)) := by
    rw [genericPoint_eq_bot_of_affine]
    have : y = ⟨⊥, Ideal.isPrime_bot⟩ := Subsingleton.elim (α := PrimeSpectrum K') _ _
    rw [this]
    exact PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ (IsFractionRing.injective A K'))
  have h := smoothOfRelativeDimension_fiber_descend π g0 y _ hy0 hfib
  obtain ⟨t₂, ht₂, hnorm⟩ := exists_ne_zero_isNormal_away A
  obtain ⟨t, ht, hdvd, hsm⟩ :=
    exists_ne_zero_smoothOfRelativeDimension_pullback π n h t₂ ht₂
  refine ⟨t, ht, hsm, ?_⟩
  -- the localization `A_t` and its fraction field `K'`
  have hu0 : IsUnit (algebraMap A K' t) :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K')).2 ht |>.isUnit
  letI : Algebra (Localization.Away t) K' := (IsLocalization.Away.lift t hu0).toAlgebra
  haveI : IsScalarTower A (Localization.Away t) K' :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq _ x).symm
  haveI : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  haveI : IsFractionRing (Localization.Away t) K' :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers t) _ K'
  let j := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t)))
  let gB := Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away t) K'))
  have hcomp : gB ≫ j = g0 := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (IsScalarTower.algebraMap_apply A (Localization.Away t) K' x).symm
  haveI : IsProper (pullback.snd π j) := inferInstance
  haveI : Smooth (pullback.snd π j) := SmoothOfRelativeDimension.smooth n _
  haveI : IsNormal (Spec (.of (Localization.Away t))) := hnorm t hdvd ht
  haveI : IsIntegral (Spec (.of (Localization.Away t))) := inferInstance
  -- the square exhibiting `C` as the generic fibre of `pullback.snd π j`
  have hP0 : IsPullback (e.inv ≫ pullback.fst π g0) f π g0 :=
    (IsPullback.of_hasPullback π g0).of_iso' e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simpa using (Iso.inv_comp_eq e).2 he.symm) (by simp) (by simp)
  have hs : IsPullback (e.inv ≫ pullback.fst π g0) f π (gB ≫ j) := by rw [hcomp]; exact hP0
  have sq := IsPullback.of_right' hs (IsPullback.of_hasPullback π j)
  haveI : GeometricallyConnected (pullback.snd π j) :=
    geometricallyConnected_of_generic _ fun E _ y hy =>
      connected_pullback_of_generic (pullback.snd π j) f _ sq E y hy
  exact geomConnectedFibres_of_geometricallyConnected _

end KLOS.Descent.E123

end

