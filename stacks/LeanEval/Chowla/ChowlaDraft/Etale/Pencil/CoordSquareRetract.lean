module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULABase
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.DeckAction
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordTorus
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordTorusStalk
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ExtensionByZeroUnique
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ExtensionByZero
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedStalkConservativity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.IntegralHigherDirectImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.Gabber.ZariskiRiemann.StalkTransitionSepClosedExtension
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.StalkwiseCriterion

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# `j_! L_{x₁⋯x_r}` is a direct summand of `π_* Λ` (coordinatewise squaring)

Proof of `ChowlaDraft.Pencil.exists_retract_coordSquare`.  The statement in `ULA.lean`
cannot be proved there since `ExtensionByZero.lean` imports `ULA.lean`; so it is proved here as
`exists_retract_coordSquare'` (same statement) from

* `exists_summand_coordSquare`: the geometric content — the `(ℤ/2)^r`-eigen-summand
  `e = ∏ (1 - σ_i)/2` of `π_*Λ` is an extension by zero of the Kummer sheaf;
* `nonempty_iso_of_isExtensionByZero`: uniqueness of extensions by zero.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

universe u

namespace ChowlaDraft.Pencil

/-- **`Rf_*` of a sheaf in degree `0` for `f` integral** is `f_*` of it in degree `0` (`f_*` is exact,
Stacks 04C2). -/
theorem nonempty_derivedPushforward_single_iso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f]
    (F : Sheaf X.smallEtaleTopology Ab.{u + 1}) :
    Nonempty ((smallEtaleDerivedPushforwardAb f).obj
        ((DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology Ab.{u + 1}) 0).obj F) ≅
      (DerivedCategory.singleFunctor (Sheaf Y.smallEtaleTopology Ab.{u + 1}) 0).obj
        ((smallEtalePushforwardAb f).obj F)) := by
  let Xd := (smallEtaleDerivedPushforwardAb f).obj
    ((DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology Ab.{u + 1}) 0).obj F)
  have hH : ∀ n : ℕ, (DerivedCategory.homologyFunctor (Sheaf Y.smallEtaleTopology Ab.{u + 1})
      (n : ℤ)).obj Xd ≅ ((smallEtalePushforwardAb f).rightDerived n).obj F := fun n =>
    Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso (smallEtalePushforwardAb f)
        (smallEtaleDerivedPushforwardAb f) (smallEtaleDerivedPushforwardAbUnit f)
        Stacks.DerivedFunctor.exists_quasiIso_isKInjective F n
  have hGE : Xd.IsGE 0 :=
    Stacks.DerivedFunctor.isGE_totalRightDerived_obj (smallEtalePushforwardAb f) _ 0
  have hLE : Xd.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
    exact (isZero_rightDerived_smallEtalePushforwardAb_of_isIntegralHom f F n
      (by omega)).of_iso (hH n)
  obtain ⟨A, ⟨eA⟩⟩ := Xd.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  let eF : A ≅ (smallEtalePushforwardAb f).obj F :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app A).symm ≪≫
      (DerivedCategory.homologyFunctor _ 0).mapIso eA.symm ≪≫ hH 0 ≪≫
      (smallEtalePushforwardAb f).rightDerivedZeroIsoSelf.app F
  exact ⟨eA ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso eF⟩


/-- **Idempotent summand, abstractly.** For an idempotent `e` in an abelian category, `S = im e` is a
retract of the source (`ι ≫ q = 𝟙`, `q ≫ ι = e`). -/
theorem image_ι_comp_factorThruImage_of_idempotent {C : Type*} [Category C] [Abelian C] {F : C}
    (e : F ⟶ F) (he : e ≫ e = e) :
    Abelian.image.ι e ≫ Abelian.factorThruImage e = 𝟙 (Abelian.image e) := by
  have h : Abelian.factorThruImage e ≫ Abelian.image.ι e = e := by simp
  rw [← cancel_epi (Abelian.factorThruImage e), ← cancel_mono (Abelian.image.ι e)]
  simp only [Category.assoc, Category.comp_id, Category.id_comp]
  rw [reassoc_of% h, h, he]

/-- A retract of `F` whose idempotent `e` is killed by a mono-preserving zero-preserving functor `G`
has `G S = 0`. -/
theorem isZero_obj_of_retract_idempotent {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] (G : C ⥤ D) [G.PreservesZeroMorphisms] [G.PreservesMonomorphisms]
    {F S : C} (ι : S ⟶ F) (q : F ⟶ S) [Mono ι] (hιq : ι ≫ q = 𝟙 S) (e : F ⟶ F) (hqe : q ≫ ι = e)
    (h0 : G.map e = 0) : Limits.IsZero (G.obj S) := by
  have h1 : G.map q ≫ G.map ι = 0 := by rw [← G.map_comp, hqe, h0]
  have h2 : G.map q = 0 := by
    rw [← cancel_mono (G.map ι), h1, zero_comp]
  rw [IsZero.iff_id_eq_zero, ← G.map_id, ← hιq, G.map_comp, h2, comp_zero]

section StalkOffTorus

/-- A geometric point `Spec φ` of `𝔸^r` off the torus has some coordinate `φ (X i) = 0`. -/
theorem exists_coord_eq_zero_of_not_mem_range (R : Type u) [CommRing R] (r : ℕ) {Ω : Type u}
    [Field Ω] (φ : MvPolynomial (Fin r) R →+* Ω)
    (hx : ∀ p, (Spec.map (CommRingCat.ofHom φ)).base p ∉ Set.range
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)))).base) :
    ∃ i, φ (MvPolynomial.X i) = 0 := by
  by_contra hne
  push Not at hne
  let p : PrimeSpectrum Ω := ⟨⊥, inferInstance⟩
  refine hx p ?_
  have hr := PrimeSpectrum.localization_away_comap_range (coordTorus R r) (coordProd R r)
  have : (Spec.map (CommRingCat.ofHom φ)).base p ∈ (PrimeSpectrum.basicOpen (coordProd R r) :
      Set (PrimeSpectrum (MvPolynomial (Fin r) R))) := by
    change PrimeSpectrum.comap φ p ∈ _
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    change ¬ φ (coordProd R r) ∈ (⊥ : Ideal Ω)
    rw [Ideal.mem_bot, coordProd, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hne i
  rw [← hr] at this
  exact this

/-- If `y` is a geometric point lifting `Spec φ` through squaring with `φ (X i) = 0`, then `σ_i`
fixes `y`. -/
theorem signChange_fixes_lift (R : Type u) [CommRing R] (r : ℕ) {Ω Ω' : Type u} [Field Ω]
    [Field Ω'] (i : Fin r)
    (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R)))
    (φ : MvPolynomial (Fin r) R →+* Ω) (hφ : x = Spec.map (CommRingCat.ofHom φ))
    (h0 : φ (MvPolynomial.X i) = 0) (y : Spec (CommRingCat.of Ω') ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R)))
    (t : Spec (CommRingCat.of Ω') ⟶ Spec (CommRingCat.of Ω)) (hy : y ≫ coordSquare R r = t ≫ x) :
    y ≫ signChange R r i = y := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective y
  obtain ⟨τ, rfl⟩ := Spec.map_surjective t
  subst hφ
  unfold coordSquare signChange at *
  simp only [← Spec.map_comp] at hy ⊢
  have hy' := Spec.map_injective hy
  have hy'' := congrArg (fun f => f.hom) hy'
  have hsq : ψ.hom (MvPolynomial.X i) ^ 2 = 0 := by
    have := DFunLike.congr_fun hy'' (MvPolynomial.X i)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
    simpa [h0] using this
  have hz : ψ.hom (MvPolynomial.X i) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hsq
  congr 1
  ext1
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
  · simp [signAlgHom]
  · by_cases hj : j = i
    · subst hj; simp [signAlgHom_apply, hz]
    · simp [signAlgHom_apply, hj]

/-- Over an algebraically closed field, the stalk of `e` vanishes as soon as some `σ_i` fixes all
lifts of the geometric point. -/
theorem map_smallEtaleStalkAb_coordIdem_eq_zero_of_isAlgClosed (R : Type u) [CommRing R] (r : ℕ)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (i : Fin r)
    (hfix : ∀ y : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R)),
      y ≫ coordSquare R r = x → y ≫ signChange R r i = y) :
    (smallEtaleStalkAb x).map (coordIdem R r ℓ hℓ2) = 0 := by
  have := isFinite_coordSquare R r
  set F := smallEtaleStalkAb x with hF
  have hs : F.map (coordSign R r ℓ i) = 𝟙 _ :=
    stalk_deckAct_eq_id (coordSquare R r) (signChange R r i) (signChange_comp_coordSquare R r i) _ x hfix
  let f : Fin r → OldEnd (coordPushConst R r ℓ) := fun j => (1 - coordSign R r ℓ j) *
    (-(((ℓ - 1) / 2 : ℕ) : OldEnd (coordPushConst R r ℓ)))
  have hf : F.map (f i) = 0 := by
    have h1 : F.map (1 - coordSign R r ℓ i) = 0 := by
      rw [Functor.map_sub, hs]
      have : F.map (1 : OldEnd (coordPushConst R r ℓ)) = 𝟙 _ := F.map_id _
      rw [this, sub_self]
    change F.map (_ ≫ (1 - coordSign R r ℓ i)) = 0
    rw [Functor.map_comp, h1, comp_zero]
  have key : ∀ l : List (Fin r), i ∈ l → F.map (l.map f).prod = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl
      rw [List.map_cons, List.prod_cons]
      change F.map ((l.map f).prod ≫ f a) = 0
      rw [Functor.map_comp]
      rcases List.mem_cons.1 hl with rfl | h
      · rw [hf, comp_zero]
      · rw [ih h, zero_comp]
  exact key _ (List.mem_finRange i)

end StalkOffTorus

/-- **Stalks off the torus** : `e` has zero stalk at geometric points on a coordinate hyperplane
(there `s_i` acts trivially on the fibre). -/
theorem map_smallEtaleStalkAb_coordIdem_eq_zero (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R)))
    (hx : ∀ p, x.base p ∉ Set.range
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)))).base) :
    (smallEtaleStalkAb x).map (coordIdem R r ℓ hℓ2) = 0 := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective x
  obtain ⟨i, hi⟩ := exists_coord_eq_zero_of_not_mem_range R r φ.hom hx
  let Ω' := AlgebraicClosure Ω
  let t : Spec (CommRingCat.of Ω') ⟶ Spec (CommRingCat.of Ω) :=
    Spec.map (CommRingCat.ofHom (algebraMap Ω Ω'))
  have h1 : (smallEtaleStalkAb (t ≫ Spec.map φ)).map (coordIdem R r ℓ hℓ2) = 0 :=
    map_smallEtaleStalkAb_coordIdem_eq_zero_of_isAlgClosed R r ℓ hℓ2 _ i fun y hy =>
      signChange_fixes_lift R r i _ φ.hom rfl hi y t hy
  ext a
  refine pointSmallEtaleExtension_sheafFiber_injective (Spec.map φ) t _ ?_
  have hn := ConcreteCategory.congr_hom
    ((pointSmallEtaleExtension (Spec.map φ) t).sheafFiber.naturality (coordIdem R r ℓ hℓ2)) a
  refine hn.trans ?_
  rw [h1, comp_zero]
  simp only [AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply, map_zero]

/-- **Sheaf-level `e`-summand of `π_* Λ`.** Let `G = (ℤ/2)^r` act on the abelian sheaf `π_*Λ` through the
deck transformations `x_i ↦ -x_i` of `π` (coordinatewise squaring) and `e = ∏_i (1 - σ_i)/2`
(`ℓ`, hence `2`, invertible).  The summand `S = eπ_*Λ` (`π_*` is exact for finite `π`, so everything
happens in degree `0`; abelian sheaves are idempotent complete: `S = im e`) restricts on the torus to the
Kummer sheaf of `x₁⋯x_r` (`π|_torus` is a `G`-torsor, the quotient by the kernel of the product character
being the cover `y² = ∏ x_i`) and has zero stalks at geometric points on a coordinate hyperplane
(there `σ_i` fixes the fibre, so `(1-σ_i)/2` acts by `0`). -/
theorem exists_sheaf_summand_coordSquare (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : R)) (h2 : IsUnit (2 : R)) :
    ∃ (S : Sheaf (Spec (CommRingCat.of (MvPolynomial (Fin r) R))).smallEtaleTopology Ab.{u + 1})
      (ι : S ⟶ (smallEtalePushforwardAb (coordSquare R r)).obj
        ((constantSheaf (Scheme.smallEtaleTopology _) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))))
      (q : (smallEtalePushforwardAb (coordSquare R r)).obj
        ((constantSheaf (Scheme.smallEtaleTopology _) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))) ⟶ S),
      ι ≫ q = 𝟙 S ∧
      Nonempty ((smallEtalePullbackAb
        (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r))))).obj S ≅
        (etaleModuleForgetAb (ZMod ℓ) (Spec (CommRingCat.of (coordTorus R r)))).obj
          (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ
            (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (coordProd R r)))) ∧
      ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω]
        (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R))),
        (∀ p, x.base p ∉ Set.range
          (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)))).base) →
        Limits.IsZero ((smallEtaleStalkAb x).obj S) := by
  have hee := coordIdem_idem R r ℓ hℓ2
  set e := coordIdem R r ℓ hℓ2 with he
  have hT := nonempty_pullback_image_coordIdem_iso R r ℓ hℓ2 h2
  have hxe : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω]
        (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R))),
        (∀ p, x.base p ∉ Set.range
          (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)))).base) →
        (smallEtaleStalkAb x).map e = 0 := fun x hx => map_smallEtaleStalkAb_coordIdem_eq_zero R r ℓ hℓ2 x hx
  refine ⟨Abelian.image e, Abelian.image.ι e, Abelian.factorThruImage e,
    image_ι_comp_factorThruImage_of_idempotent e hee, hT, ?_⟩
  intro Ω _ _ x hx'
  exact isZero_obj_of_retract_idempotent (smallEtaleStalkAb x) (Abelian.image.ι e)
    (Abelian.factorThruImage e) (image_ι_comp_factorThruImage_of_idempotent e hee) e (by simp)
    (hxe x hx')

/-- **The `e`-summand of `π_* Λ`**, in `D(X_ét)`: derived from the sheaf-level
`exists_sheaf_summand_coordSquare`. -/
theorem exists_summand_coordSquare (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : R)) (h2 : IsUnit (2 : R)) :
    ∃ (K' : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin r) R))))
      (i : K' ⟶ (smallEtaleDerivedPushforwardAb (coordSquare R r)).obj
        (smallEtaleConstantZModComplex _ ℓ))
      (p : (smallEtaleDerivedPushforwardAb (coordSquare R r)).obj
        (smallEtaleConstantZModComplex _ ℓ) ⟶ K'), i ≫ p = 𝟙 K' ∧
      IsExtensionByZero
        (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)))) K'
        (kummerSheafComplex (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (coordProd R r)) ℓ) := by
  obtain ⟨S, ι, q, hιq, ⟨e⟩, hst⟩ := exists_sheaf_summand_coordSquare R r ℓ hℓ2 hℓ h2
  haveI := isFinite_coordSquare R r
  obtain ⟨e1⟩ := nonempty_derivedPushforward_single_iso (coordSquare R r)
    ((constantSheaf (Scheme.smallEtaleTopology _) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))))
  refine ⟨(DerivedCategory.singleFunctor _ 0).obj S,
    (DerivedCategory.singleFunctor _ 0).map ι ≫ e1.inv, e1.hom ≫ (DerivedCategory.singleFunctor _ 0).map q,
    ?_, ?_, ?_⟩
  · erw [Category.assoc, Iso.inv_hom_id_assoc]
    have h := congrArg (DerivedCategory.singleFunctor
      (Sheaf (Spec (CommRingCat.of (MvPolynomial (Fin r) R))).smallEtaleTopology Ab.{u + 1}) 0).map hιq
    rw [Functor.map_comp] at h
    simpa using h
  · exact ⟨((smallEtalePullbackAb _).mapDerivedCategorySingleFunctor 0).app S ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso e⟩
  · intro Ω _ _ x hx
    have hz : Limits.IsZero ((DerivedCategory.singleFunctor Ab.{u + 1} 0).obj
        ((smallEtaleStalkAb x).obj S)) := Functor.map_isZero _ (hst x hx)
    exact hz.of_iso (((smallEtaleStalkAb x).mapDerivedCategorySingleFunctor 0).app S)

/-- `exists_retract_coordSquare` (same statement as in `ULA.lean`, proved modulo the two lemmas above). -/
theorem exists_retract_coordSquare' (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : R)) (h2 : IsUnit (2 : R))
    (K : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin r) R))))
    (hK : IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)))) K
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (coordProd R r)) ℓ)) :
    ∃ (i : K ⟶ (smallEtaleDerivedPushforwardAb (coordSquare R r)).obj
        (smallEtaleConstantZModComplex _ ℓ))
      (p : (smallEtaleDerivedPushforwardAb (coordSquare R r)).obj
        (smallEtaleConstantZModComplex _ ℓ) ⟶ K), i ≫ p = 𝟙 K := by
  obtain ⟨K', i, p, hip, hK'⟩ := exists_summand_coordSquare R r ℓ hℓ2 hℓ h2
  obtain ⟨e⟩ := nonempty_iso_of_isExtensionByZero _ hK hK'
  exact ⟨e.hom ≫ i, p ≫ e.inv, by simp [reassoc_of% hip]⟩

end ChowlaDraft.Pencil
