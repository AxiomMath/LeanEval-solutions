module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs

set_option maxSynthPendingDepth 3

/-!
# Spreading out a section of a model (`exists_spread_section`, auxiliary lemmas)

The algebraic core: a finite type algebra with a map to the fraction field lifts to every
localization-like algebra where the denominators are inverted; then the scheme-level statement for
morphisms locally of finite type.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron

universe u

namespace KLOS.Descent.E123

/-- **Algebraic core of spreading a section.**  A finite type `R`-algebra `B` with an `R`-algebra
map to `K = Frac R` maps to every `R`-algebra `R'` (injecting into `K`) in which one fixed `c ≠ 0`
is a unit, compatibly. -/
theorem exists_algHom_of_isFractionRing {R B K : Type u} [CommRing R] [IsDomain R] [CommRing B]
    [Algebra R B] [Algebra.FiniteType R B] [Field K] [Algebra R K] [IsFractionRing R K]
    (β : B →ₐ[R] K) :
    ∃ c : R, c ≠ 0 ∧ ∀ (R' : Type u) [CommRing R'] [Algebra R R'] [Algebra R' K]
      [IsScalarTower R R' K], Function.Injective (algebraMap R' K) →
      IsUnit (algebraMap R R' c) →
      ∃ β' : B →ₐ[R] R', (IsScalarTower.toAlgHom R R' K).comp β' = β := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType R B›
  choose a d h using fun i : Fin n =>
    IsFractionRing.div_surjective (A := R) (β (f (MvPolynomial.X i)))
  refine ⟨∏ i, (d i : R), ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    exact nonZeroDivisors.ne_zero (h i).1
  intro R' _ _ _ _ hinj hu
  have hdu : ∀ i, IsUnit (algebraMap R R' (d i : R)) := fun i =>
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) hu
  let y : Fin n → R' := fun i => algebraMap R R' (a i) * ↑((hdu i).unit⁻¹)
  let φ : MvPolynomial (Fin n) R →ₐ[R] R' := MvPolynomial.aeval y
  have hφ : (IsScalarTower.toAlgHom R R' K).comp φ = β.comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, φ, MvPolynomial.aeval_X, IsScalarTower.coe_toAlgHom', y,
      map_mul]
    rw [← (h i).2, div_eq_mul_inv]
    congr 1
    · rw [← IsScalarTower.algebraMap_apply]
    · apply eq_inv_of_mul_eq_one_left
      have : algebraMap R' K (algebraMap R R' (d i : R)) = algebraMap R K (d i : R) :=
        (IsScalarTower.algebraMap_apply R R' K _).symm
      rw [← this, ← map_mul]
      have := Units.inv_mul (hdu i).unit
      simp only [IsUnit.unit_spec] at this
      rw [this, map_one]
  have hker : RingHom.ker f.toRingHom ≤ RingHom.ker φ.toRingHom := by
    intro p hp
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp ⊢
    apply hinj
    have := congrArg (fun g => g p) hφ
    simp only [AlgHom.comp_apply, hp, map_zero] at this
    simpa using this
  let q := Ideal.quotientKerAlgEquivOfSurjective hf
  let L := Ideal.Quotient.liftₐ (RingHom.ker f.toRingHom) φ (fun p hp => hker hp)
  refine ⟨L.comp q.symm.toAlgHom, ?_⟩
  apply AlgHom.ext
  intro b
  obtain ⟨p, rfl⟩ := hf b
  have h1 : q.symm (f p) = Ideal.Quotient.mkₐ R _ p := by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  have := congrArg (fun g => g p) hφ
  have h2 : (L.comp q.symm.toAlgHom) (f p) = φ p := by
    change L (q.symm (f p)) = φ p
    rw [h1]
    rfl
  show algebraMap R' K ((L.comp q.symm.toAlgHom) (f p)) = β (f p)
  rw [h2]
  simpa using this

/-- **Spreading a generic point of a scheme locally of finite type.**  Let `π : T ⟶ Spec R` be locally
of finite type, `R` a domain with fraction field `K`, `x : Spec K ⟶ T` a `K`-point over `Spec R`.
There is `c ≠ 0` such that over every injecting-into-`K` `R`-algebra `R'` in which `c` is a unit,
`x` extends to an `R'`-point of `T`. -/
theorem exists_hom_of_isFractionRing {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {T : Scheme.{u}} (π : T ⟶ Spec (.of R))
    [LocallyOfFiniteType π] (x : Spec (.of K) ⟶ T)
    (hx : x ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    ∃ c : R, c ≠ 0 ∧ ∀ (R' : Type u) [CommRing R'] [Algebra R R'] [Algebra R' K]
      [IsScalarTower R R' K], Function.Injective (algebraMap R' K) →
      IsUnit (algebraMap R R' c) →
      ∃ g : Spec (.of R') ⟶ T, g ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R R')) ∧
        Spec.map (CommRingCat.ofHom (algebraMap R' K)) ≫ g = x := by
  classical
  obtain ⟨y⟩ : Nonempty (Spec (.of K)) := inferInstance
  let j := T.affineCover.idx (x y)
  let ι := T.affineCover.f j
  have hrange : Set.range x ⊆ Set.range ι := by
    rintro _ ⟨y', rfl⟩
    obtain rfl : y' = y := Subsingleton.elim _ _
    exact T.affineCover.covers (x y')
  let x' : Spec (.of K) ⟶ T.affineCover.X j := IsOpenImmersion.lift ι x hrange
  have hx' : x' ≫ ι = x := IsOpenImmersion.lift_fac ι x hrange
  obtain ⟨B, ⟨e⟩⟩ : ∃ B : CommRingCat.{u}, Nonempty (T.affineCover.X j ≅ Spec B) :=
    ⟨_, ⟨(T.affineCover.X j).isoSpec⟩⟩
  let q' : Spec B ⟶ Spec (.of R) := e.inv ≫ ι ≫ π
  let ψ : CommRingCat.of R ⟶ B := Spec.preimage q'
  have hψ : Spec.map ψ = q' := Spec.map_preimage q'
  have hft : LocallyOfFiniteType (Spec.map ψ) := by
    rw [hψ]
    dsimp only [q']
    infer_instance
  let β0 : B ⟶ CommRingCat.of K := Spec.preimage (x' ≫ e.hom)
  have hβ0 : Spec.map β0 = x' ≫ e.hom := Spec.map_preimage _
  have hcomm : ψ ≫ β0 = CommRingCat.ofHom (algebraMap R K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hβ0, hψ]
    simp only [q', Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, hx', hx]
  letI : Algebra R B := ψ.hom.toAlgebra
  haveI : Algebra.FiniteType R B := by
    have := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hft
    exact this
  let β : B →ₐ[R] K :=
    { β0.hom with
      commutes' := fun r => by
        exact congrArg (fun g => g.hom r) hcomm }
  obtain ⟨c, hc, H⟩ := exists_algHom_of_isFractionRing β
  refine ⟨c, hc, ?_⟩
  intro R' _ _ _ _ hinj hu
  obtain ⟨β', hβ'⟩ := H R' hinj hu
  let b' : B ⟶ CommRingCat.of R' := CommRingCat.ofHom β'.toRingHom
  refine ⟨Spec.map b' ≫ e.inv ≫ ι, ?_, ?_⟩
  · have : CommRingCat.ofHom (algebraMap R R') = ψ ≫ b' := by
      ext r
      exact (β'.commutes r).symm
    rw [this, Spec.map_comp, hψ]
    simp [q']
  · have h3 : b' ≫ CommRingCat.ofHom (algebraMap R' K) = β0 := by
      ext b
      exact congrArg (fun g => g b) hβ'
    rw [← Category.assoc, ← Spec.map_comp, h3, hβ0]
    simp [hx']

/-- Geometrically connected fibres are stable under base change. -/
theorem geomConnectedFibres_pullback_snd {X S : Scheme.{u}} {f : X ⟶ S} (hc : GeomConnectedFibres f)
    {S' : Scheme.{u}} (g : S' ⟶ S) : GeomConnectedFibres (pullback.snd f g) := by
  intro L' _ y
  have P2 := IsPullback.of_hasPullback (pullback.snd f g) y
  have P3 := P2.paste_horiz (IsPullback.of_hasPullback f g)
  have h := hc L' (y ≫ g)
  have e := P3.isoPullback
  exact (e.hom.homeomorph.symm.surjective).connectedSpace e.hom.homeomorph.symm.continuous

/-- The "model" property: the data `(T, π, e)` of the target of `exists_spread_curve`, without
the section. -/
def HasSpreadModel (K' : Type u) [Field K'] (Ab0 : Type u) [CommRing Ab0] [Algebra Ab0 K']
    (C : Scheme.{u}) (f : C ⟶ Spec (.of K')) (Ab : Type u) [CommRing Ab] [Algebra Ab0 Ab]
    [Algebra Ab K'] : Prop :=
  ∃ (T : Scheme.{u}) (π : T ⟶ Spec (CommRingCat.of Ab))
    (e : pullback π (Spec.map (CommRingCat.ofHom (algebraMap Ab K'))) ≅ C),
    SmoothOfRelativeDimension 1 π ∧ IsProjectiveMorphism π ∧ GeomConnectedFibres π ∧
    e.hom ≫ f = pullback.snd _ _

/-- **Base change of a model, with a section.**  Pure scheme-level form of `exists_spread_section`:
if `π₁ : T₁ ⟶ Spec A₁` has the model properties and `g : Spec A ⟶ T₁` is a morphism over a map
`φ : Spec A ⟶ Spec A₁` extending the point `x₁` of the generic fibre, then the base change `T` of `T₁`
is a model for `C` with a section. -/
theorem exists_model_with_section {A₁ A K' : Type u} [CommRing A₁] [CommRing A] [Field K']
    [Algebra A₁ A] [Algebra A K'] [Algebra A₁ K'] [IsScalarTower A₁ A K']
    (C : Scheme.{u}) (f : C ⟶ Spec (.of K')) (σ : Spec (.of K') ⟶ C) (hσ : σ ≫ f = 𝟙 _)
    (T₁ : Scheme.{u}) (π₁ : T₁ ⟶ Spec (.of A₁))
    (e₁ : pullback π₁ (Spec.map (CommRingCat.ofHom (algebraMap A₁ K'))) ≅ C)
    (hsm : SmoothOfRelativeDimension 1 π₁) (hproj : IsProjectiveMorphism π₁)
    (hgc : GeomConnectedFibres π₁)
    (he₁ : e₁.hom ≫ f = pullback.snd _ _)
    (g : Spec (.of A) ⟶ T₁) (hg : g ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap A₁ A)))
    (hgx : Spec.map (CommRingCat.ofHom (algebraMap A K')) ≫ g =
      σ ≫ e₁.inv ≫ pullback.fst _ _) :
    ∃ (T : Scheme.{u}) (π : T ⟶ Spec (CommRingCat.of A))
      (σ' : Spec (CommRingCat.of A) ⟶ T) (_ : σ' ≫ π = 𝟙 _)
      (e : pullback π (Spec.map (CommRingCat.ofHom (algebraMap A K'))) ≅ C),
      SmoothOfRelativeDimension 1 π ∧ IsProjectiveMorphism π ∧ GeomConnectedFibres π ∧
      e.hom ≫ f = pullback.snd _ _ ∧
      pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap A K')) ≫ σ') (𝟙 _)
        (by simp [‹σ' ≫ π = 𝟙 _›]) ≫ e.hom = σ := by
  let φ : Spec (.of A) ⟶ Spec (.of A₁) := Spec.map (CommRingCat.ofHom (algebraMap A₁ A))
  let ψ : Spec (.of K') ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A K'))
  let ψ₁ : Spec (.of K') ⟶ Spec (.of A₁) :=
    Spec.map (CommRingCat.ofHom (algebraMap A₁ K'))
  have hcomp : ψ ≫ φ = ψ₁ := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact (IsScalarTower.algebraMap_apply A₁ A K' a).symm
  have hsec : g ≫ π₁ = 𝟙 _ ≫ φ := by rw [hg, Category.id_comp]
  let σ' : Spec (.of A) ⟶ pullback π₁ φ := pullback.lift g (𝟙 _) hsec
  have hσ' : σ' ≫ pullback.snd π₁ φ = 𝟙 _ := pullback.lift_snd _ _ _
  have P3 := (IsPullback.of_hasPullback (pullback.snd π₁ φ) ψ).paste_horiz
    (IsPullback.of_hasPullback π₁ φ)
  rw [hcomp] at P3
  let e' := P3.isoPullback
  refine ⟨pullback π₁ φ, pullback.snd π₁ φ, σ', hσ', e' ≪≫ e₁, ?_, ?_, ?_, ?_, ?_⟩
  · exact (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback π₁ φ) hsm
  · exact IsProjectiveMorphism.baseChange hproj φ
  · exact geomConnectedFibres_pullback_snd hgc φ
  · simp only [Iso.trans_hom, Category.assoc, e']
    rw [he₁]
    exact P3.isoPullback_hom_snd
  · have hinv : e₁.inv ≫ pullback.snd π₁ ψ₁ = f := by
      rw [Iso.inv_comp_eq, he₁]
    have key : pullback.lift (ψ ≫ σ') (𝟙 _) (by simp [hσ']) ≫ e'.hom = σ ≫ e₁.inv := by
      have hfst : e'.hom ≫ pullback.fst π₁ ψ₁ =
          pullback.fst (pullback.snd π₁ φ) ψ ≫ pullback.fst π₁ φ := P3.isoPullback_hom_fst
      have hsnd : e'.hom ≫ pullback.snd π₁ ψ₁ = pullback.snd (pullback.snd π₁ φ) ψ :=
        P3.isoPullback_hom_snd
      have h5 : σ' ≫ pullback.fst π₁ φ = g := pullback.lift_fst _ _ _
      apply pullback.hom_ext
      · simp only [Category.assoc, hfst, pullback.lift_fst_assoc, h5]
        exact hgx
      · simp only [Category.assoc, hsnd, pullback.lift_snd, hinv, hσ]
    rw [Iso.trans_hom, ← Category.assoc, key, Category.assoc, Iso.inv_hom_id, Category.comp_id]

open KLOS.Descent in
/-- **G1b (spreading the section).**  Given a model over every localization at `s₀`, the point `σ`
spreads: after inverting a further `a`, the (base changed) model has a section restricting to `σ`
(a morphism from `Spec K' = lim Spec Ab_{s'}` to a scheme locally of finite type factors through a
finite stage, and `π ∘ σ' = 𝟙` since `Ab → K'` is injective). -/
theorem exists_spread_section (K' : Type u) [Field K']
    (Ab0 : Type u) [CommRing Ab0] [IsDomain Ab0] [Algebra Ab0 K'] [IsFractionRing Ab0 K']
    (C : Scheme.{u}) (f : C ⟶ Spec (.of K'))
    (σ : Spec (.of K') ⟶ C) (hσ : σ ≫ f = 𝟙 _) (s₀ : Ab0) (hs₀ : s₀ ≠ 0)
    (hmodel : ∀ (Ab : Type u) [CommRing Ab] [Algebra Ab0 Ab] [IsLocalization.Away s₀ Ab]
      [Algebra Ab K'] [IsScalarTower Ab0 Ab K'], HasSpreadModel K' Ab0 C f Ab) :
    ∃ (s : Ab0) (_ : s ≠ 0), ∀ (Ab : Type u) [CommRing Ab] [Algebra Ab0 Ab]
      [IsLocalization.Away s Ab] [Algebra Ab K'] [IsScalarTower Ab0 Ab K'],
      ∃ (T : Scheme.{u}) (π : T ⟶ Spec (CommRingCat.of Ab))
        (σ' : Spec (CommRingCat.of Ab) ⟶ T) (_ : σ' ≫ π = 𝟙 _)
        (e : pullback π (Spec.map (CommRingCat.ofHom (algebraMap Ab K'))) ≅ C),
        SmoothOfRelativeDimension 1 π ∧ IsProjectiveMorphism π ∧ GeomConnectedFibres π ∧
        e.hom ≫ f = pullback.snd _ _ ∧
        pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap Ab K')) ≫ σ') (𝟙 _)
          (by simp [‹σ' ≫ π = 𝟙 _›]) ≫ e.hom = σ := by
  classical
  have hu0 : IsUnit (algebraMap Ab0 K' s₀) :=
    (map_ne_zero_iff _ (IsFractionRing.injective Ab0 K')).2 hs₀ |>.isUnit
  letI : Algebra (Localization.Away s₀) K' := (IsLocalization.Away.lift s₀ hu0).toAlgebra
  haveI : IsScalarTower Ab0 (Localization.Away s₀) K' :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq _ x).symm
  haveI : IsDomain (Localization.Away s₀) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hs₀)
  haveI : IsFractionRing (Localization.Away s₀) K' :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers s₀) _ K'
  obtain ⟨T₁, π₁, e₁, hsm, hproj, hgc, he₁⟩ := hmodel (Localization.Away s₀)
  haveI : Smooth π₁ := by
    haveI := hsm
    exact SmoothOfRelativeDimension.smooth 1 π₁
  have hinv : e₁.inv ≫ pullback.snd π₁
      (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away s₀) K'))) = f := by
    rw [Iso.inv_comp_eq, he₁]
  have hx : (σ ≫ e₁.inv ≫ pullback.fst _ _) ≫ π₁ =
      Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away s₀) K')) := by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc e₁.inv, hinv, ← Category.assoc σ f, hσ,
      Category.id_comp]
  obtain ⟨c, hc, H⟩ := exists_hom_of_isFractionRing π₁ _ hx
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hac⟩ := IsLocalization.surj (Submonoid.powers s₀) c
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hac
    exact hc ((mul_eq_zero.1 hac).resolve_right
      (IsUnit.ne_zero (IsLocalization.map_units (Localization.Away s₀) (⟨s₀ ^ k, k, rfl⟩ : Submonoid.powers s₀))))
  refine ⟨s₀ * a, mul_ne_zero hs₀ ha, ?_⟩
  intro Ab _ _ _ _ _
  have hsU : IsUnit (algebraMap Ab0 Ab (s₀ * a)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hsU
  have hs0U : IsUnit (algebraMap Ab0 Ab s₀) := isUnit_of_mul_isUnit_left hsU
  have haU : IsUnit (algebraMap Ab0 Ab a) := isUnit_of_mul_isUnit_right hsU
  letI : Algebra (Localization.Away s₀) Ab := (IsLocalization.Away.lift s₀ hs0U).toAlgebra
  haveI : IsScalarTower Ab0 (Localization.Away s₀) Ab :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq _ x).symm
  haveI : IsScalarTower (Localization.Away s₀) Ab K' := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    have : algebraMap (Localization.Away s₀) K' =
        (algebraMap Ab K').comp (algebraMap (Localization.Away s₀) Ab) := by
      refine IsLocalization.ringHom_ext (Submonoid.powers s₀) (RingHom.ext fun y => ?_)
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    exact congrArg (fun g => g x) this
  haveI : IsFractionRing Ab K' :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (s₀ * a)) Ab K'
  have hcU : IsUnit (algebraMap (Localization.Away s₀) Ab c) := by
    have h1 := congrArg (algebraMap (Localization.Away s₀) Ab) hac
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h1
    refine isUnit_of_mul_isUnit_left (y := algebraMap Ab0 Ab (s₀ ^ k)) ?_
    rw [h1]
    exact haU
  obtain ⟨g, hg, hgx⟩ := H Ab (IsFractionRing.injective Ab K') hcU
  exact exists_model_with_section C f σ hσ T₁ π₁ e₁ hsm hproj hgc he₁ g hg hgx

end KLOS.Descent.E123

end
