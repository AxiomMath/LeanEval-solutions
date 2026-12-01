module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadProj

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `exists_smoothOver_of_rational_fibre`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

theorem rank_eq_of_isStdRel {A B : Type u} [CommRing A] [CommRing B] (ψ : A →+* B) [Nontrivial B]
    {n m : ℕ} (hn : ψ.IsStandardSmoothOfRelativeDimension n)
    (hm : ψ.IsStandardSmoothOfRelativeDimension m) : n = m := by
  letI := ψ.toAlgebra
  haveI : Algebra.IsStandardSmoothOfRelativeDimension n A B := hn
  haveI : Algebra.IsStandardSmoothOfRelativeDimension m A B := hm
  have h1 : Module.rank B Ω[B⁄A] = n :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := A) (S := B) n
  have h2 : Module.rank B Ω[B⁄A] = m :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := A) (S := B) m
  exact_mod_cast h1.symm.trans h2

theorem exists_away_isStdRel {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (q : Ideal S)
    [q.IsPrime] {k : ℕ} (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension k) φ) :
    ∃ a : S, a ∉ q ∧ RingHom.IsStandardSmoothOfRelativeDimension k
      ((algebraMap S (Localization.Away a)).comp φ) := by
  obtain ⟨s, hs, h⟩ := h
  by_contra hcon
  push Not at hcon
  have hle : Ideal.span s ≤ q := Ideal.span_le.2 fun a ha => by
    by_contra haq
    exact hcon a haq (h a ha)
  rw [hs] at hle
  exact (Ideal.IsPrime.ne_top ‹_›) (top_le_iff.mp hle)

theorem ring_dim_unique {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (q : Ideal S)
    [q.IsPrime] {n m : ℕ}
    (hn : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) φ)
    (hm : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension m) φ) : n = m := by
  obtain ⟨a, ha, han⟩ := exists_away_isStdRel φ q hn
  obtain ⟨b, hb, hbm⟩ := exists_away_isStdRel φ q hm
  letI := φ.toAlgebra
  let Sa := Localization.Away a
  let T := Localization.Away (algebraMap S Sa b)
  let Sb := Localization.Away b
  let T' := Localization.Away (algebraMap S Sb a)
  have hT : IsLocalization.Away (a * b) T := inferInstance
  have hT' : IsLocalization.Away (a * b) T' := inferInstance
  let e : T ≃ₐ[S] T' := IsLocalization.algEquiv (Submonoid.powers (a * b)) T T'
  have h1 : RingHom.IsStandardSmoothOfRelativeDimension n ((algebraMap S T).comp φ) := by
    have := (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway
      n).2 T (algebraMap S Sa b) ((algebraMap S Sa).comp φ) han
    rwa [← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq S Sa T] at this
  have h2 : RingHom.IsStandardSmoothOfRelativeDimension m ((algebraMap S T').comp φ) := by
    have := (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway
      m).2 T' (algebraMap S Sb a) ((algebraMap S Sb).comp φ) hbm
    rwa [← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq S Sb T'] at this
  have h3 : RingHom.IsStandardSmoothOfRelativeDimension m ((algebraMap S T).comp φ) := by
    have he : (algebraMap S T').comp φ = e.toRingEquiv.toRingHom.comp ((algebraMap S T).comp φ) := by
      rw [← RingHom.comp_assoc]
      congr 1
      ext x
      exact (e.commutes x).symm
    rw [he] at h2
    have h4 := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := m)).left _
      e.toRingEquiv.symm h2
    rwa [← RingHom.comp_assoc, show e.toRingEquiv.symm.toRingHom.comp e.toRingEquiv.toRingHom
      = RingHom.id _ from by ext x; simp, RingHom.id_comp] at h4
  have hnt : Nontrivial T :=
    (IsLocalization.toLocalizationMap (Submonoid.powers (a * b)) T).nontrivial (by
      rintro ⟨k, hk⟩
      have hk' : (a * b) ^ k ∈ q := by
        have : (a * b) ^ k = 0 := hk
        rw [this]; exact q.zero_mem
      rcases Ideal.IsPrime.mem_or_mem ‹q.IsPrime› (‹q.IsPrime›.mem_of_pow_mem k hk') with h | h
      · exact ha h
      · exact hb h)
  exact rank_eq_of_isStdRel _ h1 h3

theorem smoothRel_dim_unique {T S : Scheme.{u}} (g : T ⟶ S) [Nonempty T] {n m : ℕ}
    (hn : SmoothOfRelativeDimension n g) (hm : SmoothOfRelativeDimension m g) : n = m := by
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g t)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage g.continuous)
  have h1 := HasRingHomProperty.appLE (P := @SmoothOfRelativeDimension n) g hn ⟨U, hU⟩ ⟨V, hV⟩ hVU
  have h2 := HasRingHomProperty.appLE (P := @SmoothOfRelativeDimension m) g hm ⟨U, hU⟩ ⟨V, hV⟩ hVU
  exact ring_dim_unique _ (hV.primeIdealOf ⟨t, hxV⟩).asIdeal h1 h2

theorem good_dim_eq {X Y : Scheme.{u}} (f : X ⟶ Y) {F : Type u} [Field F]
    (σ : Spec (.of F) ⟶ Y) {n m : ℕ}
    (hfib : SmoothOfRelativeDimension n (pullback.snd f σ)) (V : X.Opens)
    (hV : SmoothOfRelativeDimension m (V.ι ≫ f)) (x : X) (hxV : x ∈ V) (s : Spec (.of F))
    (hx : f.base x = σ.base s) : m = n := by
  let a : pullback (V.ι ≫ f) σ ⟶ pullback f σ :=
    pullback.map (V.ι ≫ f) σ f σ V.ι (𝟙 _) (𝟙 _) (by simp) (by simp)
  have ha : a ≫ pullback.snd f σ = pullback.snd (V.ι ≫ f) σ := by simp [a]
  have hpb : IsPullback a (pullback.fst (V.ι ≫ f) σ) (pullback.fst f σ) V.ι := by
    have p : IsPullback (a ≫ pullback.snd f σ) (pullback.fst (V.ι ≫ f) σ) σ (V.ι ≫ f) := by
      rw [ha]; exact (IsPullback.of_hasPullback (V.ι ≫ f) σ).flip
    exact IsPullback.of_right p (by simp [a]) (IsPullback.of_hasPullback f σ).flip
  haveI : IsOpenImmersion a :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip inferInstance
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange.{u} m
  have h1 : SmoothOfRelativeDimension m (pullback.snd (V.ι ≫ f) σ) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension m)
      (IsPullback.of_hasPullback (V.ι ≫ f) σ) hV
  have h2 : SmoothOfRelativeDimension n (pullback.snd (V.ι ≫ f) σ) := by
    rw [← ha]
    have := smoothOfRelativeDimension_comp 0 n a (pullback.snd f σ)
    rwa [Nat.zero_add] at this
  haveI : Nonempty (pullback (V.ι ≫ f) σ : Scheme.{u}) := by
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.ι ≫ f) (g := σ)
      (⟨x, hxV⟩ : V) s hx
    exact ⟨z⟩
  exact smoothRel_dim_unique _ h1 h2

theorem smoothRel_comp_of_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) {m : ℕ} {U : Y.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U)
    (h : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension m) :
    SmoothOfRelativeDimension m (V.ι ≫ f) := by
  haveI : IsAffine V.toScheme := hV
  refine ⟨fun y => ⟨U, hU, ⊤, isAffineOpen_top _, trivial, fun z _ => e z.2, ?_⟩⟩
  have hiso : IsIso (V.ι.appLE V ⊤ (by simp)) := by
    rw [Scheme.Opens.ι_appLE]
    have heq : V.ι ''ᵁ ⊤ = V := TopologicalSpace.Opens.ext (by simp)
    have : (homOfLE (x := V.ι ''ᵁ ⊤) (y := V) (by simp)) = eqToHom heq := Subsingleton.elim _ _
    rw [this]
    exact Functor.map_isIso X.presheaf (eqToHom heq).op
  rw [← Scheme.Hom.appLE_comp_appLE (V.ι) f U V ⊤ e (by simp), CommRingCat.hom_comp]
  exact ((RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := m)).cancel_right_isIso
    (f.appLE U V e) (V.ι.appLE V ⊤ _)).2 h

theorem exists_goodOpen_of_formallySmooth_stalk {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (x : X) (H : (f.stalkMap x).hom.FormallySmooth) :
    ∃ (m : ℕ) (V : X.Opens), x ∈ V ∧ SmoothOfRelativeDimension m (V.ι ≫ f) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.continuous)
  replace hU : IsAffineOpen U := hU
  replace hV : IsAffineOpen V := hV
  replace hVU : V ≤ f ⁻¹ᵁ U := hVU
  replace hxV : x ∈ V := hxV
  have := f.finitePresentation_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  have : Algebra.IsSmoothAt _ _ := (formallySmooth_stalkMap_iff U hU V hV hVU hxV).mp H
  obtain ⟨r, hrx, hr⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth Γ(Y, U)
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have hxr : x ∈ X.basicOpen r := by
    have h1 : hV.fromSpec (hV.primeIdealOf ⟨x, hxV⟩) ∈ X.basicOpen r := by
      have h2 : hV.primeIdealOf ⟨x, hxV⟩ ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen r := by
        rw [hV.fromSpec_preimage_basicOpen]
        exact (PrimeSpectrum.mem_basicOpen _ _).2 hrx
      exact h2
    rwa [hV.fromSpec_primeIdealOf] at h1
  have hstd : (f.appLE U (X.basicOpen r) ((X.basicOpen_le r).trans hVU)).hom.IsStandardSmooth := by
    have := hV.isLocalization_basicOpen r
    have hr' : (algebraMap Γ(Y, U) (Localization.Away r)).IsStandardSmooth :=
      RingHom.isStandardSmooth_algebraMap.mpr hr
    convert!
      RingHom.isStandardSmooth_respectsIso.1 _
        (IsLocalization.algEquiv (.powers r) _ Γ(X, X.basicOpen r)).toRingEquiv hr'
    ext a
    refine Eq.trans ?_ (AlgEquiv.commutes
      (IsLocalization.algEquiv (.powers r) (Localization.Away r) Γ(X, X.basicOpen r)) _).symm
    exact (ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_map f hVU (homOfLE (X.basicOpen_le r)).op) a).symm
  letI := (f.appLE U (X.basicOpen r) ((X.basicOpen_le r).trans hVU)).hom.toAlgebra
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hstd.out
  refine ⟨P.dimension, X.basicOpen r, hxr,
    smoothRel_comp_of_appLE f hU (hV.basicOpen r) ((X.basicOpen_le r).trans hVU) ?_⟩
  exact (P.isStandardSmoothOfRelativeDimension rfl :
    Algebra.IsStandardSmoothOfRelativeDimension _ _ _)

section IsSmoothAtFlat

open TensorProduct IsLocalRing Algebra

local notation "𝓀[" R "]" => IsLocalRing.ResidueField R

/-- Copy of `Algebra.IsSmoothAt.of_formallySmooth_fiber` with flatness only at the stalk. -/
theorem isSmoothAt_of_flat_stalk {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] (p : Ideal R) (q : Ideal S)
    [p.IsPrime] [q.IsPrime] [q.LiesOver p] [Algebra.FormallySmooth p.ResidueField (p.Fiber S)]
    [hfl : letI := Localization.AtPrime.algebraOfLiesOver p q
      Module.Flat (Localization.AtPrime p) (Localization.AtPrime q)] :
    Algebra.IsSmoothAt R q := by
  let Rp := Localization.AtPrime p
  let Sp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let Sq := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  let f : Sp →ₐ[S] Sq := IsLocalization.liftAlgHom (M := Algebra.algebraMapSubmonoid S p.primeCompl)
        (f := Algebra.ofId _ _) (by
      rintro ⟨_, x, hx, rfl⟩
      simpa using! IsLocalization.map_units (M := q.primeCompl) Sq ⟨algebraMap _ _ x,
        by simp_all [q.over_def p]⟩)
  algebraize [f.toRingHom]
  have : IsScalarTower R Sp Sq := .to₁₃₄ _ S _ _
  have : IsScalarTower Rp Sp Sq := .of_algebraMap_eq' <| by
    apply IsLocalization.ringHom_ext p.primeCompl
    simp only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  have : IsLocalization (Algebra.algebraMapSubmonoid Sp q.primeCompl) Sq :=
    .isLocalization_of_submonoid_le _ _ (Algebra.algebraMapSubmonoid S p.primeCompl) _
    (by rintro _ ⟨x, hx, rfl⟩; simp_all [q.over_def p])
  have : Algebra.FinitePresentation Rp Sp := by
    have : Algebra.IsPushout R Rp S Sp :=
      .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
    exact .equiv (Algebra.IsPushout.equiv R Rp S Sp)
  have : Algebra.FormallySmooth 𝓀[Rp] (𝓀[Rp] ⊗[Rp] Sq) := by
    let : Algebra S (𝓀[Rp] ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    have : Algebra.FormallySmooth 𝓀[Rp] ((𝓀[Rp] ⊗[R] S) ⊗[S] Sq) :=
      .comp _ (𝓀[Rp] ⊗[R] S) _
    let e : 𝓀[Rp] ⊗[R] S ≃ₐ[S] S ⊗[R] 𝓀[Rp] :=
      { __ := Algebra.TensorProduct.comm _ _ _, commutes' _ := rfl }
    let e' : (𝓀[Rp] ⊗[R] S) ⊗[S] Sq ≃ₐ[R] 𝓀[Rp] ⊗[Rp] Sq :=
      ((Algebra.TensorProduct.comm _ _ _).restrictScalars R).trans <|
      ((Algebra.TensorProduct.congr (.refl (R := S)) e).restrictScalars R).trans <|
      ((Algebra.TensorProduct.cancelBaseChange _ _ S _ _).restrictScalars R).trans <|
      (Algebra.TensorProduct.comm _ _ _).trans (Algebra.TensorProduct.equivOfCompatibleSMul ..)
    have : e'.toAlgHom.comp (IsScalarTower.toAlgHom R p.ResidueField _) =
        IsScalarTower.toAlgHom _ _ _ := by ext
    let e'' : (𝓀[Rp] ⊗[R] S) ⊗[S] Sq ≃ₐ[𝓀[Rp]] 𝓀[Rp] ⊗[Rp] Sq :=
      { __ := e', commutes' r := congr($this r) }
    exact .of_equiv e''
  have := Algebra.FormallySmooth.of_formallySmooth_residueField_tensor
    (R := Rp) (S := Sq) (P := Sp) (Algebra.algebraMapSubmonoid _ q.primeCompl)
  exact .comp R Rp Sq

end IsSmoothAtFlat

theorem stalk_formallySmooth_of_fiber_ring {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] {x : X} (hflat : (f.stalkMap x).hom.Flat)
    (U : Y.Opens) (hU : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    (hxV : x ∈ V)
    (hfib : letI := (f.appLE U V hVU).hom.toAlgebra
      Algebra.FormallySmooth (hU.primeIdealOf ⟨f x, hVU hxV⟩).asIdeal.ResidueField
        ((hU.primeIdealOf ⟨f x, hVU hxV⟩).asIdeal.Fiber Γ(X, V))) :
    (f.stalkMap x).hom.FormallySmooth := by
  have h0 := f.finitePresentation_appLE hU hV hVU
  letI := (f.appLE U V hVU).hom.toAlgebra
  haveI : Algebra.FinitePresentation Γ(Y, U) Γ(X, V) := h0
  rw [formallySmooth_stalkMap_iff U hU V hV hVU hxV]
  let p := (hU.primeIdealOf ⟨f x, hVU hxV⟩).asIdeal
  let q := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have : q.LiesOver p :=
    ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV).1).symm⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  have hfl : Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) := by
    rw [← RingHom.flat_algebraMap_iff]
    exact (RingHom.Flat.respectsIso.arrow_mk_iso_iff
      (IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hxV)).1 hflat
  have : Algebra.FormallySmooth p.ResidueField (p.Fiber Γ(X, V)) := hfib
  exact isSmoothAt_of_flat_stalk p q

theorem smooth_fiber_comp_openImmersion_sm {A X Y : Scheme.{u}} (j : A ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Y) (y : Y) (h : Smooth (f.fiberToSpecResidueField y)) :
    Smooth ((j ≫ f).fiberToSpecResidueField y) := by
  let a : pullback (j ≫ f) (Y.fromSpecResidueField y) ⟶ pullback f (Y.fromSpecResidueField y) :=
    pullback.lift (pullback.fst (j ≫ f) (Y.fromSpecResidueField y) ≫ j)
      (pullback.snd (j ≫ f) (Y.fromSpecResidueField y)) (by rw [Category.assoc]; exact pullback.condition)
  have ha1 : a ≫ pullback.fst f (Y.fromSpecResidueField y) =
      pullback.fst (j ≫ f) (Y.fromSpecResidueField y) ≫ j := pullback.lift_fst _ _ _
  have ha2 : a ≫ pullback.snd f (Y.fromSpecResidueField y) =
      pullback.snd (j ≫ f) (Y.fromSpecResidueField y) := pullback.lift_snd _ _ _
  have ha : a ≫ f.fiberToSpecResidueField y = (j ≫ f).fiberToSpecResidueField y := ha2
  have hpb : IsPullback a (pullback.fst (j ≫ f) (Y.fromSpecResidueField y))
      (pullback.fst f (Y.fromSpecResidueField y)) j := by
    have p : IsPullback (a ≫ pullback.snd f (Y.fromSpecResidueField y))
        (pullback.fst (j ≫ f) (Y.fromSpecResidueField y)) (Y.fromSpecResidueField y) (j ≫ f) := by
      rw [ha2]; exact (IsPullback.of_hasPullback (j ≫ f) (Y.fromSpecResidueField y)).flip
    exact IsPullback.of_right p ha1
      (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)).flip
  haveI : IsOpenImmersion a :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip inferInstance
  haveI : SmoothOfRelativeDimension 0 a := inferInstance
  haveI : Smooth a := SmoothOfRelativeDimension.smooth 0 a
  rw [← ha]
  exact MorphismProperty.comp_mem (@Smooth) a _ ‹Smooth a› h

theorem formallySmooth_fiber_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (y : Y)
    (hy : y ∈ U) (hfib : Smooth (f.fiberToSpecResidueField y)) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    Algebra.FormallySmooth (hU.primeIdealOf ⟨y, hy⟩).asIdeal.ResidueField
      ((hU.primeIdealOf ⟨y, hy⟩).asIdeal.Fiber Γ(X, V)) := by
  letI := (f.appLE U V hVU).hom.toAlgebra
  let g : Spec Γ(X, V) ⟶ Spec Γ(Y, U) := Spec.map (f.appLE U V hVU)
  have hsq : g ≫ hU.fromSpec = hV.fromSpec ≫ f := IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU
  let P : Spec Γ(Y, U) := hU.primeIdealOf ⟨y, hy⟩
  have hPy : hU.fromSpec P = y := hU.fromSpec_primeIdealOf ⟨y, hy⟩
  have h1 : Smooth ((hV.fromSpec ≫ f).fiberToSpecResidueField y) :=
    smooth_fiber_comp_openImmersion_sm _ f y hfib
  have h2 : Smooth ((g ≫ hU.fromSpec).fiberToSpecResidueField (hU.fromSpec P)) := by
    rw [hsq, hPy]; exact h1
  have hpbk : IsPullback (𝟙 _) g (g ≫ hU.fromSpec) hU.fromSpec :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  have h3 := isPullback_fiberToSpecResidueField_of_isPullback hpbk P
  have h4 : Smooth (g.fiberToSpecResidueField P) :=
    MorphismProperty.of_isPullback (P := @Smooth) h3 h2
  have h5 : Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap P.asIdeal.ResidueField (P.asIdeal.Fiber Γ(X, V))))) := by
    haveI : MorphismProperty.RespectsIso @Smooth := smooth_isStableUnderBaseChange.respectsIso
    rw [← MorphismProperty.arrow_mk_iso_iff (P := @Smooth)
      (Spec.fiberToSpecResidueFieldIso Γ(Y, U) Γ(X, V) P)]
    exact h4
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom] at h5
  exact RingHom.formallySmooth_algebraMap.mp (RingHom.Smooth.formallySmooth h5)

theorem stalk_formallySmooth_of_flat_smooth_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (x : X) (hflat : (f.stalkMap x).hom.Flat)
    (hfib : Smooth (f.fiberToSpecResidueField (f x))) : (f.stalkMap x).hom.FormallySmooth := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.continuous)
  exact stalk_formallySmooth_of_fiber_ring f hflat U hU V hV hVU hxV
    (formallySmooth_fiber_of_smooth f hU hV hVU (f x) (hVU hxV) hfib)

theorem smooth_fiber_of_smooth_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) {F : Type u} [Field F]
    (σ : Spec (.of F) ⟶ Y) (hfib : Smooth (pullback.snd f σ)) (s : Spec (.of F)) :
    Smooth (f.fiberToSpecResidueField (σ s)) := by
  have h := isPullback_fiberToSpecResidueField_of_isPullback
    (IsPullback.of_hasPullback f σ) s
  have h1 : Smooth ((pullback.snd f σ).fiberToSpecResidueField s) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback (pullback.snd f σ) ((Spec (.of F)).fromSpecResidueField s)) hfib
  have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (Spec.map (σ.residueFieldMap s)) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine ⟨fun t => ?_⟩
      obtain ⟨z⟩ : Nonempty (Spec ((Spec (.of F)).residueField s)) := inferInstance
      exact ⟨z, Subsingleton.elim _ _⟩
    · rw [HasRingHomProperty.Spec_iff (P := @Flat)]
      letI := (σ.residueFieldMap s).hom.toAlgebra
      haveI : Module.Free (Y.residueField (σ s)) ((Spec (.of F)).residueField s) :=
          Module.Free.of_divisionRing _ _
      exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_free)
    · infer_instance
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
    (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)) h.flip hQ h1

theorem isZariskiLocalAtSource_smoothRel (n : ℕ) :
    IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} n) := by
  haveI : HasRingHomProperty (@SmoothOfRelativeDimension n)
        (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)) := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource.{u} _ _ this

/-- Assembly: if every point over `σ` has an open neighbourhood `V` with `V → Y` smooth of relative
dimension `n`, and `f` is proper, then `f` is smooth of relative dimension `n` over a neighbourhood
of `σ`. -/
theorem exists_smoothOver_of_good_opens {n : ℕ} {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {F : Type u} [Field F] (σ : Spec (.of F) ⟶ Y)
    (H : ∀ (x : X) (s : Spec (.of F)), f.base x = σ.base s →
      ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f)) :
    ∃ Ω : Y.Opens, (∀ s, σ.base s ∈ Ω) ∧ SmoothOver n f Ω := by
  classical
  let M : X.Opens := ⨆ V : {V : X.Opens // SmoothOfRelativeDimension n (V.ι ≫ f)}, V.1
  have hC : IsClosed (f.base '' (M : Set X)ᶜ) := f.isClosedMap _ M.2.isClosed_compl
  refine ⟨⟨(f.base '' (M : Set X)ᶜ)ᶜ, hC.isOpen_compl⟩, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, hx, hxs⟩ := hs
    obtain ⟨V, hxV, hV⟩ := H x s hxs
    exact hx (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩)
  · haveI := isZariskiLocalAtSource_smoothRel.{u} n
    unfold SmoothOver
    refine IsZariskiLocalAtSource.of_iSup_eq_top
      (fun V : {V : X.Opens // SmoothOfRelativeDimension n (V.ι ≫ f)} =>
        (f ⁻¹ᵁ ⟨(f.base '' (M : Set X)ᶜ)ᶜ, hC.isOpen_compl⟩).ι ⁻¹ᵁ V.1) ?_ ?_
    · rw [eq_top_iff]
      rintro ⟨w, hw⟩ -
      have hwM : w ∈ M := by
        by_contra h
        exact hw ⟨w, h, rfl⟩
      obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp hwM
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨V, hV⟩
    · rintro ⟨V, hV⟩
      set W : X.Opens := f ⁻¹ᵁ ⟨(f.base '' (M : Set X)ᶜ)ᶜ, hC.isOpen_compl⟩ with hW
      have hle : Set.range ((W.ι ⁻¹ᵁ V).ι ≫ W.ι).base ⊆ Set.range V.ι.base := by
        rintro _ ⟨⟨w, hw⟩, rfl⟩
        exact ⟨⟨w.1, hw⟩, rfl⟩
      let j : (W.ι ⁻¹ᵁ V).toScheme ⟶ V.toScheme := IsOpenImmersion.lift V.ι _ hle
      have hj : j ≫ V.ι = (W.ι ⁻¹ᵁ V).ι ≫ W.ι := IsOpenImmersion.lift_fac _ _ hle
      rw [← Category.assoc ((W.ι ⁻¹ᵁ V).ι), ← hj, Category.assoc]
      exact IsZariskiLocalAtSource.comp hV j

end KLOS.Lsim

end
