module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordSquareOnStalk

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# `j_{I!} L_I` is a direct summand of `π_{I*} Λ` (squaring of the `I`-coordinates)

The `I`-version of `CoordSquareRetract.lean`.  The statement `exists_retract_coordSquareOn`
of `ULA.lean` cannot be proved there (`ExtensionByZero.lean` imports `ULA.lean`), so it is proved here as
`exists_retract_coordSquareOn'` from:

* `nonempty_pullback_image_coordIdemOn_iso`: on the torus `{∏_I x_i ≠ 0}` the `e_I`-summand is the
  Kummer sheaf of `∏_I x_i` (from `isIso_stalk_coordKummerMapOn`);
* `map_smallEtaleStalkAb_coordIdemOn_eq_zero`: `e_I` has zero stalk where some `x_i = 0`, `i ∈ I`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

universe u

namespace ChowlaDraft.Pencil

/-- **Core torus statement** (`I`-version): a morphism from the Kummer sheaf of `∏_I x_i`
to `j_I⁻¹ (im e_I)` which is an isomorphism on every geometric stalk. -/
theorem exists_stalkwise_iso_kummer_to_pullback_image_on (R : Type u) [CommRing R] (r : ℕ)
    (I : Finset (Fin r)) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R)) :
    ∃ ψ : (etaleModuleForgetAb (ZMod ℓ)
          (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))).obj
          (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ
            (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))
              (coordProdOn R r I))) ⟶
        (smallEtalePullbackAb
          (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
            (Localization.Away (coordProdOn R r I)))))).obj
          (Abelian.image (coordIdemOn R r I ℓ hℓ2)),
      ∀ x : GeometricPoint (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I)))),
        IsIso ((smallEtaleStalkAb x.hom).map ψ) :=
  ⟨coordKummerMapOn R r I ℓ hℓ2, isIso_stalk_coordKummerMapOn R r I ℓ hℓ2 h2⟩

/-- **Torus identification** (`I`-version): `j_I⁻¹ (im e_I)` is the Kummer sheaf of `∏_I x_i`,
`j_I : {∏_I x_i ≠ 0} ⊂ 𝔸^r`. -/
theorem nonempty_pullback_image_coordIdemOn_iso (R : Type u) [CommRing R] (r : ℕ)
    (I : Finset (Fin r)) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R)) :
    Nonempty ((smallEtalePullbackAb
        (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
          (Localization.Away (coordProdOn R r I)))))).obj
          (Abelian.image (coordIdemOn R r I ℓ hℓ2)) ≅
        (etaleModuleForgetAb (ZMod ℓ)
          (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))).obj
          (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ
            (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))
              (coordProdOn R r I)))) := by
  obtain ⟨ψ, hψ⟩ := exists_stalkwise_iso_kummer_to_pullback_image_on R r I ℓ hℓ2 h2
  haveI : IsIso ψ := (isIso_iff_forall_isIso_smallEtaleStalkAb ψ).2 hψ
  exact ⟨(asIso ψ).symm⟩

section StalkOffTorusOn

open scoped Classical in
/-- A geometric point `Spec φ` of `𝔸^r` off the `I`-torus has some coordinate `φ (X i) = 0`, `i ∈ I`. -/
theorem exists_coord_eq_zero_of_not_mem_range_on (R : Type u) [CommRing R] (r : ℕ)
    (I : Finset (Fin r)) {Ω : Type u} [Field Ω] (φ : MvPolynomial (Fin r) R →+* Ω)
    (hx : ∀ p, (Spec.map (CommRingCat.ofHom φ)).base p ∉ Set.range
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I))))).base) :
    ∃ i ∈ I, φ (MvPolynomial.X i) = 0 := by
  by_contra hne
  push Not at hne
  let p : PrimeSpectrum Ω := ⟨⊥, inferInstance⟩
  refine hx p ?_
  have hr := PrimeSpectrum.localization_away_comap_range (Localization.Away (coordProdOn R r I))
    (coordProdOn R r I)
  have : (Spec.map (CommRingCat.ofHom φ)).base p ∈ (PrimeSpectrum.basicOpen (coordProdOn R r I) :
      Set (PrimeSpectrum (MvPolynomial (Fin r) R))) := by
    change PrimeSpectrum.comap φ p ∈ _
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    change ¬ φ (coordProdOn R r I) ∈ (⊥ : Ideal Ω)
    rw [Ideal.mem_bot, coordProdOn, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => hne i hi
  rw [← hr] at this
  exact this

open scoped Classical in
/-- If `y` lifts `Spec φ` through `π_I` with `φ (X i) = 0`, `i ∈ I`, then `σ_i` fixes `y`. -/
theorem signChange_fixes_lift_on (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r))
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] (i : Fin r) (hi : i ∈ I)
    (φ : MvPolynomial (Fin r) R →+* Ω) (h0 : φ (MvPolynomial.X i) = 0)
    (y : Spec (CommRingCat.of Ω') ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R)))
    (t : Spec (CommRingCat.of Ω') ⟶ Spec (CommRingCat.of Ω))
    (hy : y ≫ coordSquareOn R r I = t ≫ Spec.map (CommRingCat.ofHom φ)) :
    y ≫ signChange R r i = y := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective y
  obtain ⟨τ, rfl⟩ := Spec.map_surjective t
  unfold coordSquareOn signChange at *
  simp only [← Spec.map_comp] at hy ⊢
  have hy' := Spec.map_injective hy
  have hy'' := congrArg (fun f => f.hom) hy'
  have hsq : ψ.hom (MvPolynomial.X i) ^ 2 = 0 := by
    have := DFunLike.congr_fun hy'' (MvPolynomial.X i)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
    simpa [h0, hi] using this
  have hz : ψ.hom (MvPolynomial.X i) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hsq
  congr 1
  ext1
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
  · simp [signAlgHom]
  · by_cases hj : j = i
    · subst hj; simp [signAlgHom_apply, hz]
    · simp [signAlgHom_apply, hj]

/-- Over an algebraically closed field, the stalk of `e_I` vanishes as soon as some `σ_i`, `i ∈ I`,
fixes all lifts of the geometric point. -/
theorem map_smallEtaleStalkAb_coordIdemOn_eq_zero_of_isAlgClosed (R : Type u) [CommRing R] (r : ℕ)
    (I : Finset (Fin r)) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω]
    (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (i : Fin r)
    (hi : i ∈ I)
    (hfix : ∀ y : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R)),
      y ≫ coordSquareOn R r I = x → y ≫ signChange R r i = y) :
    (smallEtaleStalkAb x).map (coordIdemOn R r I ℓ hℓ2) = 0 := by
  have := isFinite_coordSquareOn R r I
  set F := smallEtaleStalkAb x with hF
  have hs : F.map (coordSignOn R r I ℓ i) = 𝟙 _ := by
    have := stalk_deckAct_eq_id (coordSquareOn R r I) (signChange R r i)
      (signChange_comp_coordSquareOn R r I hi) (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))) x hfix
    simpa [coordSignOn, signActOn, hi] using this
  let f : Fin r → OldEnd (coordPushConstOn R r I ℓ) := fun j => (1 - coordSignOn R r I ℓ j) *
    (-(((ℓ - 1) / 2 : ℕ) : OldEnd (coordPushConstOn R r I ℓ)))
  have hf : F.map (f i) = 0 := by
    have h1 : F.map (1 - coordSignOn R r I ℓ i) = 0 := by
      rw [Functor.map_sub, hs]
      have : F.map (1 : OldEnd (coordPushConstOn R r I ℓ)) = 𝟙 _ := F.map_id _
      rw [this, sub_self]
    change F.map (_ ≫ (1 - coordSignOn R r I ℓ i)) = 0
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
  exact key _ (Finset.mem_toList.2 hi)

end StalkOffTorusOn

/-- **Stalks off the torus** (`I`-version): `e_I` has zero stalk at geometric points where some
`x_i = 0`, `i ∈ I` (there `s_i` acts trivially on the fibre). -/
theorem map_smallEtaleStalkAb_coordIdemOn_eq_zero (R : Type u) [CommRing R] (r : ℕ)
    (I : Finset (Fin r)) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R)))
    (hx : ∀ p, x.base p ∉ Set.range
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I))))).base) :
    (smallEtaleStalkAb x).map (coordIdemOn R r I ℓ hℓ2) = 0 := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective x
  obtain ⟨i, hiI, hi⟩ := exists_coord_eq_zero_of_not_mem_range_on R r I φ.hom hx
  let Ω' := AlgebraicClosure Ω
  let t : Spec (CommRingCat.of Ω') ⟶ Spec (CommRingCat.of Ω) :=
    Spec.map (CommRingCat.ofHom (algebraMap Ω Ω'))
  have h1 : (smallEtaleStalkAb (t ≫ Spec.map φ)).map (coordIdemOn R r I ℓ hℓ2) = 0 :=
    map_smallEtaleStalkAb_coordIdemOn_eq_zero_of_isAlgClosed R r I ℓ hℓ2 _ i hiI fun y hy =>
      signChange_fixes_lift_on R r I i hiI φ.hom hi y t hy
  ext a
  refine pointSmallEtaleExtension_sheafFiber_injective (Spec.map φ) t _ ?_
  have hn := ConcreteCategory.congr_hom
    ((pointSmallEtaleExtension (Spec.map φ) t).sheafFiber.naturality (coordIdemOn R r I ℓ hℓ2)) a
  refine hn.trans ?_
  rw [h1, comp_zero]
  simp only [AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply, map_zero]

/-- The `e_I`-summand of `π_{I*} Λ`, in `D(X_ét)`. -/
theorem exists_summand_coordSquareOn (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R)) :
    ∃ (K' : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin r) R))))
      (i : K' ⟶ (smallEtaleDerivedPushforwardAb (coordSquareOn R r I)).obj
        (smallEtaleConstantZModComplex _ ℓ))
      (p : (smallEtaleDerivedPushforwardAb (coordSquareOn R r I)).obj
        (smallEtaleConstantZModComplex _ ℓ) ⟶ K'), i ≫ p = 𝟙 K' ∧
      IsExtensionByZero
        (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
          (Localization.Away (coordProdOn R r I))))) K'
        (kummerSheafComplex (algebraMap (MvPolynomial (Fin r) R)
          (Localization.Away (coordProdOn R r I)) (coordProdOn R r I)) ℓ) := by
  have hee := coordIdemOn_idem R r I ℓ hℓ2
  set e := coordIdemOn R r I ℓ hℓ2 with he
  obtain ⟨T⟩ := nonempty_pullback_image_coordIdemOn_iso R r I ℓ hℓ2 h2
  have hst : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω]
      (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R))),
      (∀ p, x.base p ∉ Set.range
        (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
          (Localization.Away (coordProdOn R r I))))).base) →
      Limits.IsZero ((smallEtaleStalkAb x).obj (Abelian.image e)) := by
    intro Ω _ _ x hx'
    exact isZero_obj_of_retract_idempotent (smallEtaleStalkAb x) (Abelian.image.ι e)
      (Abelian.factorThruImage e) (image_ι_comp_factorThruImage_of_idempotent e hee) e (by simp)
      (map_smallEtaleStalkAb_coordIdemOn_eq_zero R r I ℓ hℓ2 x hx')
  haveI : IsFinite (coordSquareOn R r I) := isFinite_coordSquareOn R r I
  obtain ⟨e1⟩ := nonempty_derivedPushforward_single_iso (coordSquareOn R r I)
    ((constantSheaf (Scheme.smallEtaleTopology _) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))))
  refine ⟨(DerivedCategory.singleFunctor _ 0).obj (Abelian.image e),
    (DerivedCategory.singleFunctor _ 0).map (Abelian.image.ι e) ≫ e1.inv,
    e1.hom ≫ (DerivedCategory.singleFunctor _ 0).map (Abelian.factorThruImage e), ?_, ?_, ?_⟩
  · erw [Category.assoc, Iso.inv_hom_id_assoc]
    have h := congrArg (DerivedCategory.singleFunctor
      (Sheaf (Spec (CommRingCat.of (MvPolynomial (Fin r) R))).smallEtaleTopology Ab.{u + 1}) 0).map
      (image_ι_comp_factorThruImage_of_idempotent e hee)
    rw [Functor.map_comp] at h
    simpa using h
  · exact ⟨((smallEtalePullbackAb _).mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso T⟩
  · intro Ω _ _ x hx
    have hz : Limits.IsZero ((DerivedCategory.singleFunctor Ab.{u + 1} 0).obj
        ((smallEtaleStalkAb x).obj (Abelian.image e))) := Functor.map_isZero _ (hst x hx)
    exact hz.of_iso (((smallEtaleStalkAb x).mapDerivedCategorySingleFunctor 0).app _)

/-- `exists_retract_coordSquareOn` (same statement as in `ULA.lean`). -/
theorem exists_retract_coordSquareOn' (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hℓ : IsUnit (ℓ : R)) (h2 : IsUnit (2 : R))
    (K : smallEtaleDerivedCategory (Spec (CommRingCat.of (MvPolynomial (Fin r) R))))
    (hK : IsExtensionByZero
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I))))) K
      (kummerSheafComplex (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I)) (coordProdOn R r I)) ℓ)) :
    ∃ (i : K ⟶ (smallEtaleDerivedPushforwardAb (coordSquareOn R r I)).obj
        (smallEtaleConstantZModComplex _ ℓ))
      (p : (smallEtaleDerivedPushforwardAb (coordSquareOn R r I)).obj
        (smallEtaleConstantZModComplex _ ℓ) ⟶ K), i ≫ p = 𝟙 K := by
  obtain ⟨K', i, p, hip, hK'⟩ := exists_summand_coordSquareOn R r I ℓ hℓ2 h2
  obtain ⟨e⟩ := nonempty_iso_of_isExtensionByZero _ hK hK'
  exact ⟨e.hom ≫ i, p ≫ e.inv, by simp [reassoc_of% hip]⟩

end ChowlaDraft.Pencil
