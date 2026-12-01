module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveCover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NodesLntAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxShrink
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GRelJacobianK2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJAway
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Model

set_option maxSynthPendingDepth 3

/-!
# Restriction of relative-Jacobian data along a localisation `Ab → Ab'`

Generic machinery (shared by `RelJacCover.exists_maxPair` and `RelJacCover.ofGen`): for a
`k`-algebra `Ab'` that is a localisation `IsLocalization.Away s Ab'` of the chart ring `Ab`, restrict
the chart, `degZero`, relative Jacobian, Abel–Jacobi model, ... to `Spec Ab' ⊆ Spec Ab`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  TensorProduct Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.G

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Descent

/-- A nonzero finitely generated algebra over an algebraically closed field has a `k`-point. -/
theorem nonempty_algHom_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k] {R : Type u}
    [CommRing R] [Nontrivial R] [Algebra k R] [Algebra.FiniteType k R] :
    Nonempty (R →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType k (R ⧸ m) := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  haveI : Module.Finite k (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  haveI : Algebra.IsIntegral k (R ⧸ m) := Algebra.IsIntegral.of_finite k _
  let e : k ≃ₐ[k] R ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ m))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := R ⧸ m))
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩


section Sections

variable {A A' : Type u} [CommRing A] [CommRing A'] (ι : A →+* A')
  (J : Over (Spec (CommRingCat.of A))) [GrpObj J]

/-- `J(A) → J'(A')` for the base change `J' = J ×_A A'`. -/
def sectionsRestrict : Sections J →* Sections (baseChangeOver ι J) :=
  (sectionsPullback ι J).symm.toMonoidHom.comp (PtsAt.ofSection J ι)

/-- The base-change adjunction identifies `ofSection J' ψ' (sectionsRestrict x)` with
`ofSection J (ψ' ∘ ι) x`. -/
theorem ptsPullback_ofSection_sectionsRestrict {L : Type u} [CommRing L] (ψ' : A' →+* L)
    (x : Sections J) :
    ptsPullback ι J ψ' (PtsAt.ofSection (baseChangeOver ι J) ψ' (sectionsRestrict ι J x)) =
    PtsAt.ofSection J (ψ'.comp ι) x := by
  rw [ptsPullback_ofSection]
  simp [sectionsRestrict]

/-- `J(A) → J(A')` is injective for an injective map of domains and `J` an abelian scheme over `A`. -/
theorem ofSection_injective_of_injective [IsDomain A] [IsDomain A'] (hι : Function.Injective ι)
    [IsAbelianScheme J] : Function.Injective (PtsAt.ofSection J ι) := by
  intro s t hst
  let ιF : FractionRing A →+* FractionRing A' :=
    IsLocalization.map (FractionRing A') ι (M := nonZeroDivisors A) (T := nonZeroDivisors A')
      (fun x hx => mem_nonZeroDivisors_of_ne_zero fun h0 =>
        nonZeroDivisors.ne_zero hx (hι (by rw [h0, map_zero])))
  have e : (algebraMap A' (FractionRing A')).comp ι = ιF.comp (algebraMap A (FractionRing A)) := by
    ext x
    simp only [ιF, RingHom.comp_apply]
    exact (IsLocalization.map_eq (M := nonZeroDivisors A) (S := FractionRing A) (T := nonZeroDivisors A') _ _).symm
  have h1 := congrArg (PtsAt.map J (algebraMap A' (FractionRing A')) rfl) hst
  rw [PtsAt.map_ofSection, PtsAt.map_ofSection] at h1
  rw [e] at h1
  have h2 : ∀ u : Sections J, PtsAt.ofSection J (ιF.comp (algebraMap A (FractionRing A))) u =
      PtsAt.map J ιF rfl (PtsAt.ofSection J (algebraMap A (FractionRing A)) u) := fun u => by
    rw [PtsAt.map_ofSection]
  rw [h2, h2] at h1
  exact KLOS.Neron.Spec.G.ofSection_injective_fractionRing J (PtsAt.map_injective_of_field J ιF _ h1)

end Sections

section AwayMul

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] (g a : A)

/-- The canonical map `A_g → A_{g a}`. -/
def awayMulMap : Localization.Away g →+* Localization.Away (g * a) :=
  IsLocalization.Away.lift g (g := algebraMap A (Localization.Away (g * a)))
    (isUnit_of_mul_isUnit_left (y := algebraMap A (Localization.Away (g * a)) a)
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (g * a)))

theorem awayMulMap_comp : (awayMulMap g a).comp (algebraMap A (Localization.Away g)) =
    algebraMap A (Localization.Away (g * a)) :=
  IsLocalization.Away.lift_comp g _

/-- `A_{g a}` is the localisation of `A_g` at (the image of) `a`. -/
theorem isLocalization_away_awayMul (ha : a ≠ 0) :
    letI : Algebra (Localization.Away g) (Localization.Away (g * a)) := (awayMulMap g a).toAlgebra
    IsLocalization.Away (algebraMap A (Localization.Away g) a) (Localization.Away (g * a)) := by
  let S := Localization.Away g
  let T0 := Localization.Away (algebraMap A S a)
  let e : T0 ≃ₐ[A] Localization.Away (g * a) :=
    IsLocalization.algEquiv (Submonoid.powers (g * a)) T0 (Localization.Away (g * a))
  have hcomp : e.toRingEquiv.toRingHom.comp (algebraMap S T0) = awayMulMap g a := by
    refine IsLocalization.ringHom_ext (Submonoid.powers g) ?_
    ext x
    simp only [RingHom.comp_apply, RingHom.coe_comp, RingEquiv.toRingHom_eq_coe,
      AlgEquiv.toRingEquiv_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv]
    have h1 : algebraMap S T0 (algebraMap A S x) = algebraMap A T0 x :=
      (IsScalarTower.algebraMap_apply A S T0 x).symm
    rw [h1, e.commutes]
    exact (RingHom.congr_fun (awayMulMap_comp g a) x).symm
  have hT0 : IsLocalization.Away (algebraMap A S a) T0 := inferInstance
  have := (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers (algebraMap A S a))
    e.toRingEquiv).mp hT0
  rw [hcomp] at this
  exact this

end AwayMul

end KLOS.Descent

namespace KLOS.Neron.Spec.G

section Chart

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}}
  {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab Ab' : Type u} [CommRing Ab] [CommRing Ab'] [Algebra k Ab] [Algebra k Ab'] [Algebra Ab Ab']
  [IsScalarTower k Ab Ab'] [IsGBase k Ab] [IsGBase k Ab']

/-- The restriction of a chart `c : Spec Ab ↪ U` along a localisation `Ab → Ab'`. -/
def Chart.restrictAlg {p : U ⟶ Spec (CommRingCat.of k)} (c : Chart p Ab) (s : Ab)
    [IsLocalization.Away s Ab'] : Chart p Ab' where
  ι := Spec.map (CommRingCat.ofHom (algebraMap Ab Ab')) ≫ c.ι
  isOpenImmersion := by
    haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Ab Ab'))) :=
      IsOpenImmersion.of_isLocalization s
    haveI := c.isOpenImmersion
    infer_instance
  comp := by
    rw [Category.assoc, c.comp, ← Spec.map_comp]
    congr 2
    ext x
    exact (IsScalarTower.algebraMap_apply k Ab Ab' x).symm

theorem Chart.restrictAlg_pt {p : U ⟶ Spec (CommRingCat.of k)} (c : Chart p Ab) (s : Ab)
    [IsLocalization.Away s Ab'] (φ : Ab' →ₐ[k] k) :
    (c.restrictAlg (Ab' := Ab') s).pt φ = c.pt (φ.comp (IsScalarTower.toAlgHom k Ab Ab')) := by
  apply Subtype.ext
  simp only [Chart.pt, Chart.restrictAlg, ← Category.assoc, ← Spec.map_comp]
  rfl

section DegZero

variable [SmoothOfRelativeDimension 1 π] [Flat π] [IsProper π]

theorem mem_degZero_iff_degAt (hfp : FinitePresentation π) (c : Chart (j ≫ cb) Ab) (φ0 : Ab →ₐ[k] k)
    (x : T.picardGroup) : x ∈ degZero c π ↔ degAt c π φ0.toRingHom x = 0 := by
  constructor
  · intro hx
    have := (KLOS.Descent.G.mem_degZero_iff_rational (π := π) c x).1 hx φ0
    exact (mem_picDegZero_iff_degAt c π φ0.toRingHom x).1 this
  · intro hx
    refine (KLOS.Descent.G.mem_degZero_iff_rational (π := π) c x).2 fun φ => ?_
    refine (mem_picDegZero_iff_degAt c π φ.toRingHom x).2 ?_
    rw [degAt_eq_degAt c π hfp φ.toRingHom φ0.toRingHom x]
    exact hx

theorem degAt_restrictAlg (c : Chart (j ≫ cb) Ab) (s : Ab) [IsLocalization.Away s Ab']
    {L : Type u} [Field L] (ψ : Ab' →+* L) (x : T.picardGroup) :
    degAt (c.restrictAlg (Ab' := Ab') s) π ψ x =
      degAt c π (ψ.comp (algebraMap Ab Ab')) x := rfl

/-- `degZero` does not depend on the chart: it is unchanged by restriction to a localisation. -/
theorem degZero_restrictAlg [IsAlgClosed k] (hfp : FinitePresentation π) (c : Chart (j ≫ cb) Ab) (s : Ab)
    [IsLocalization.Away s Ab'] : degZero (c.restrictAlg (Ab' := Ab') s) π = degZero c π := by
  obtain ⟨φ0⟩ : Nonempty (Ab' →ₐ[k] k) := KLOS.Descent.nonempty_algHom_of_isAlgClosed
  ext x
  rw [mem_degZero_iff_degAt hfp _ φ0, mem_degZero_iff_degAt hfp c (φ0.comp (IsScalarTower.toAlgHom k Ab Ab'))]
  rfl

end DegZero

section RelJac

open KLOS.Descent (sectionsRestrict ptsPullback_ofSection_sectionsRestrict
  ofSection_injective_of_injective)

variable (h : GSetting k Cb U T cb j π) [IsAlgClosed k]
  [SmoothOfRelativeDimension 1 π] [Flat π] [IsProper π]

theorem algebraMap_injective_of_away {k₀ : Type u} [Field k₀] {B B' : Type u} [CommRing B]
    [CommRing B'] [Algebra k₀ B] [Algebra B B'] [IsGBase k₀ B] [IsDomain B'] [Nontrivial B']
    (s : B) [IsLocalization.Away s B'] : Function.Injective (algebraMap B B') := by
  have hs : s ≠ 0 := by
    rintro rfl
    have := IsLocalization.Away.algebraMap_isUnit (S := B') (0 : B)
    rw [map_zero] at this
    exact not_isUnit_zero this
  exact IsLocalization.injective B' (powers_le_nonZeroDivisors_of_noZeroDivisors hs)

/-- The map `Φ'` of the restricted relative Jacobian: `Φ` followed by `J(Ab) → J'(Ab')`. -/
def RelJacobian.restrictΦ (hfp : FinitePresentation π) {c : Chart (j ≫ cb) Ab}
    (R : RelJacobian h c) (s : Ab) [IsLocalization.Away s Ab'] :
    Multiplicative (degZero (c.restrictAlg (Ab' := Ab') s) π) →*
      Sections (KLOS.Descent.baseChangeOver (algebraMap Ab Ab') R.J) :=
  (sectionsRestrict (algebraMap Ab Ab') R.J).comp
    (R.Φ.comp (AddMonoidHom.toMultiplicative
      (AddSubgroup.inclusion (degZero_restrictAlg (Ab' := Ab') hfp c s).le)))

/-- The pullback `Pic` isomorphism of the identification of the two fibres. -/
theorem restrictAlg_picEmbedding_aux (hfp : FinitePresentation π) {c : Chart (j ≫ cb) Ab}
    (R : RelJacobian h c) (s : Ab) [IsLocalization.Away s Ab'] {L : Type u} [Field L]
    (ψ' : Ab' →+* L) (ψ0 : Ab →+* L) (hψ : ψ'.comp (algebraMap Ab Ab') = ψ0)
    (ι0 : PtsAt R.J ψ0 →* Multiplicative (baseFibre c π ψ0).picardGroup)
    (hinj : Function.Injective ι0)
    (hcomp : ∀ x : degZero c π, ι0 (PtsAt.ofSection R.J ψ0 (R.Φ (Multiplicative.ofAdd x))) =
      Multiplicative.ofAdd (pullbackPicardHom (baseFibreι c π ψ0) (x : T.picardGroup))) :
    ∃ ι' : PtsAt (KLOS.Descent.baseChangeOver (algebraMap Ab Ab') R.J) ψ' →*
        Multiplicative (baseFibre (c.restrictAlg (Ab' := Ab') s) π ψ').picardGroup,
      Function.Injective ι' ∧ ∀ x : degZero (c.restrictAlg (Ab' := Ab') s) π,
        ι' (PtsAt.ofSection _ ψ' (R.restrictΦ h hfp s (Multiplicative.ofAdd x))) =
          Multiplicative.ofAdd (pullbackPicardHom (baseFibreι (c.restrictAlg (Ab' := Ab') s) π ψ')
            (x : T.picardGroup)) := by
  subst hψ
  have hEq : Spec.map (CommRingCat.ofHom (ψ'.comp (algebraMap Ab Ab'))) ≫ c.ι =
      Spec.map (CommRingCat.ofHom ψ') ≫ (c.restrictAlg (Ab' := Ab') s).ι := by
    simp only [Chart.restrictAlg, ← Category.assoc, ← Spec.map_comp]
    rfl
  let e : baseFibre (c.restrictAlg (Ab' := Ab') s) π ψ' ≅
      baseFibre c π (ψ'.comp (algebraMap Ab Ab')) :=
    pullback.congrHom rfl hEq.symm
  have he : e.hom ≫ baseFibreι c π (ψ'.comp (algebraMap Ab Ab')) =
      baseFibreι (c.restrictAlg (Ab' := Ab') s) π ψ' := by
    simp only [e, baseFibreι, pullback.congrHom_hom, pullback.map,
      Category.comp_id]
    exact pullback.lift_fst _ _ _
  let P : Multiplicative (baseFibre c π (ψ'.comp (algebraMap Ab Ab'))).picardGroup →*
      Multiplicative (baseFibre (c.restrictAlg (Ab' := Ab') s) π ψ').picardGroup :=
    AddMonoidHom.toMultiplicative (pullbackPicardHom e.hom)
  have hP : Function.Injective P := by
    intro a b hab
    have := congrArg (fun z => (pullbackPicardHom e.inv) (Multiplicative.toAdd z)) hab
    simp only [P, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd] at this
    rw [← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply, e.inv_hom_id,
      pullbackPicardHom_id] at this
    exact this
  refine ⟨P.comp (ι0.comp (KLOS.Descent.ptsPullback (algebraMap Ab Ab') R.J ψ').toMonoidHom),
    hP.comp (hinj.comp (KLOS.Descent.ptsPullback (algebraMap Ab Ab') R.J ψ').injective), ?_⟩
  intro x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, RelJacobian.restrictΦ]
  rw [ptsPullback_ofSection_sectionsRestrict]
  have := hcomp (AddSubgroup.inclusion (degZero_restrictAlg (Ab' := Ab') hfp c s).le x)
  simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd]
  rw [this]
  show Multiplicative.ofAdd (pullbackPicardHom e.hom
    (pullbackPicardHom (baseFibreι c π (ψ'.comp (algebraMap Ab Ab'))) x.1)) = _
  rw [← pullbackPicardHom_comp_apply, he]

theorem RelJacobian.restrictAlg_picEmbedding (hfp : FinitePresentation π) {c : Chart (j ≫ cb) Ab}
    (R : RelJacobian h c) (s : Ab) [IsLocalization.Away s Ab'] :
    HasPicEmbedding (c.restrictAlg (Ab' := Ab') s) π (KLOS.Descent.baseChangeOver (algebraMap Ab Ab') R.J)
      (degZero (c.restrictAlg (Ab' := Ab') s) π) (R.restrictΦ h hfp s) := by
  classical
  obtain ⟨L, hL, φ0, hfin, ⟨σ0, hσ0⟩, ι0, hinj, hcomp⟩ := R.picEmbedding
  letI : Algebra (FractionRing Ab) L := φ0.toAlgebra
  have hs : s ≠ 0 := by
    rintro rfl
    have := IsLocalization.Away.algebraMap_isUnit (S := Ab') (0 : Ab)
    rw [map_zero] at this
    exact not_isUnit_zero this
  have hu : IsUnit (algebraMap Ab (FractionRing Ab) s) :=
    IsLocalization.map_units (FractionRing Ab) ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩
  letI : Algebra Ab' (FractionRing Ab) :=
    (IsLocalization.Away.lift s (g := algebraMap Ab (FractionRing Ab)) hu).toAlgebra
  have hcm : ∀ x : Ab, algebraMap Ab (FractionRing Ab) x =
      algebraMap Ab' (FractionRing Ab) (algebraMap Ab Ab' x) := fun x =>
    (DFunLike.congr_fun (IsLocalization.Away.lift_comp (S := Ab') s
      (g := algebraMap Ab (FractionRing Ab)) hu) x).symm
  haveI : IsScalarTower Ab Ab' (FractionRing Ab) := IsScalarTower.of_algebraMap_eq hcm
  haveI : IsFractionRing Ab' (FractionRing Ab) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers s) Ab'
      (FractionRing Ab)
  let e' : FractionRing Ab' ≃ₐ[Ab'] FractionRing Ab := FractionRing.algEquiv Ab' (FractionRing Ab)
  let φ : FractionRing Ab' →+* L := φ0.comp e'.toRingEquiv.toRingHom
  have he' : ∀ x : Ab', e' (algebraMap Ab' (FractionRing Ab') x) = algebraMap Ab' (FractionRing Ab) x :=
    fun x => e'.commutes x
  have hψ : (φ.comp (algebraMap Ab' (FractionRing Ab'))).comp (algebraMap Ab Ab') =
      φ0.comp (algebraMap Ab (FractionRing Ab)) := by
    ext x
    change φ0 (e' (algebraMap Ab' (FractionRing Ab') (algebraMap Ab Ab' x))) = _
    rw [he', ← hcm]
    rfl
  letI : Algebra (FractionRing Ab') L := φ.toAlgebra
  have hfin' : Module.Finite (FractionRing Ab') L := by
    letI : Algebra (FractionRing Ab') (FractionRing Ab) := e'.toRingEquiv.toRingHom.toAlgebra
    haveI : IsScalarTower (FractionRing Ab') (FractionRing Ab) L :=
      IsScalarTower.of_algebraMap_eq fun x => rfl
    haveI : Module.Finite (FractionRing Ab') (FractionRing Ab) :=
      Module.Finite.of_surjective (Algebra.linearMap (FractionRing Ab') (FractionRing Ab))
        e'.surjective
    exact Module.Finite.trans (FractionRing Ab) L
  refine ⟨L, hL, φ, hfin', ⟨σ0, ?_⟩, ?_⟩
  · rw [hσ0, ← hψ]
    simp only [Chart.restrictAlg, ← Category.assoc, ← Spec.map_comp]
    rfl
  · exact restrictAlg_picEmbedding_aux h hfp R s _ _ hψ ι0 hinj hcomp

/-- Restriction of the relative Jacobian to a localisation `Spec Ab' ⊆ Spec Ab`. -/
def RelJacobian.restrictAlg (hfp : FinitePresentation π) {c : Chart (j ≫ cb) Ab}
    (R : RelJacobian h c) (s : Ab) [IsLocalization.Away s Ab'] :
    RelJacobian h (c.restrictAlg (Ab' := Ab') s) := by
  letI := KLOS.Descent.pullback_isCommMonObj (Spec.map (CommRingCat.ofHom (algebraMap Ab Ab'))) R.J
  haveI := KLOS.Descent.isAbelianScheme_pullback
    (Spec.map (CommRingCat.ofHom (algebraMap Ab Ab'))) R.J
  exact
    { J := KLOS.Descent.baseChangeOver (algebraMap Ab Ab') R.J
      Φ := R.restrictΦ h hfp s
      vanishes := by
        intro φ' x hx
        rw [Chart.restrictAlg_pt] at hx
        have hv := R.vanishes (φ'.comp (IsScalarTower.toAlgHom k Ab Ab')) ⟨x.1, by
          rw [← degZero_restrictAlg (Ab' := Ab') hfp c s]; exact x.2⟩ hx
        unfold VanishesAt at hv ⊢
        apply (KLOS.Descent.ptsPullback (algebraMap Ab Ab') R.J φ'.toRingHom).injective
        simp only [RelJacobian.restrictΦ, MonoidHom.comp_apply]
        rw [ptsPullback_ofSection_sectionsRestrict, map_one]
        exact hv
      ker_generic := by
        intro x hx
        have hmem : x.1 ∈ degZero c π := by
          rw [← degZero_restrictAlg (Ab' := Ab') hfp c s]; exact x.2
        have h1 : PtsAt.ofSection R.J (algebraMap Ab Ab') (R.Φ (Multiplicative.ofAdd ⟨x.1, hmem⟩)) = 1 := by
          have := congrArg (KLOS.Descent.sectionsPullback (algebraMap Ab Ab') R.J) hx
          simp only [RelJacobian.restrictΦ, KLOS.Descent.sectionsRestrict, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulEquiv.apply_symm_apply, map_one] at this
          exact this
        have h2 : R.Φ (Multiplicative.ofAdd ⟨x.1, hmem⟩) = 1 :=
          ofSection_injective_of_injective (algebraMap Ab Ab') R.J
            (algebraMap_injective_of_away (k₀ := k) s) (h1.trans (map_one _).symm)
        exact R.ker_generic ⟨x.1, hmem⟩ h2
      picEmbedding := R.restrictAlg_picEmbedding h hfp s }

end RelJac

section ModelRestrict

variable {p : U ⟶ Spec (CommRingCat.of k)} (π : T ⟶ U)
  (c : Chart p Ab) (s : Ab) [IsLocalization.Away s Ab']

/-- `T_{φ ∘ ι} ≅ T_φ` for the chart `c' = c.restrictAlg s`, `ι = algebraMap Ab Ab'`. -/
def ringFibreIso {R : Type u} [CommRing R] (φ : Ab' →+* R) :
    ringFibre c π (φ.comp (algebraMap Ab Ab')) ≅
      ringFibre (c.restrictAlg (Ab' := Ab') s) π φ :=
  pullback.congrHom rfl (by
    simp only [Chart.restrictAlg, ← Category.assoc, ← Spec.map_comp]
    rfl)

@[reassoc (attr := simp)]
theorem ringFibreIso_hom_fst {R : Type u} [CommRing R] (φ : Ab' →+* R) :
    (ringFibreIso (Ab' := Ab') π c s φ).hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp [ringFibreIso, pullback.congrHom_hom]

@[reassoc (attr := simp)]
theorem ringFibreIso_hom_snd {R : Type u} [CommRing R] (φ : Ab' →+* R) :
    (ringFibreIso (Ab' := Ab') π c s φ).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [ringFibreIso, pullback.congrHom_hom]

/-- `T_{ψ ∘ ι} ≅ T_ψ` for a field point `ψ` of `Ab'`. -/
def baseFibreIso {L : Type u} [Field L] (ψ : Ab' →+* L) :
    baseFibre c π (ψ.comp (algebraMap Ab Ab')) ≅
      baseFibre (c.restrictAlg (Ab' := Ab') s) π ψ :=
  ringFibreIso (Ab' := Ab') π c s ψ

@[reassoc (attr := simp)]
theorem baseFibreIso_hom_ι {L : Type u} [Field L] (ψ : Ab' →+* L) :
    (baseFibreIso (Ab' := Ab') π c s ψ).hom ≫ baseFibreι (c.restrictAlg (Ab' := Ab') s) π ψ =
      baseFibreι c π (ψ.comp (algebraMap Ab Ab')) :=
  ringFibreIso_hom_fst π c s ψ

@[reassoc (attr := simp)]
theorem baseFibreIso_hom_π {L : Type u} [Field L] (ψ : Ab' →+* L) :
    (baseFibreIso (Ab' := Ab') π c s ψ).hom ≫ baseFibreπ (c.restrictAlg (Ab' := Ab') s) π ψ =
      baseFibreπ c π (ψ.comp (algebraMap Ab Ab')) :=
  ringFibreIso_hom_snd π c s ψ

theorem ringFibreMap_fst {R L : Type u} [CommRing R] [Field L] (φ : Ab →+* R) (t : R →+* L) :
    ringFibreMap c π φ t ≫ pullback.fst _ _ = baseFibreι c π (t.comp φ) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem ringFibreMap_snd {R L : Type u} [CommRing R] [Field L] (φ : Ab →+* R) (t : R →+* L) :
    ringFibreMap c π φ t ≫ pullback.snd _ _ =
      baseFibreπ c π (t.comp φ) ≫ Spec.map (CommRingCat.ofHom t) :=
  pullback.lift_snd _ _ _

theorem baseFibreIso_square {L L' : Type u} [Field L] [Field L'] {ψ : Ab' →+* L} {ψ' : Ab' →+* L'}
    (ρ : L →+* L') (hρ : ρ.comp ψ = ψ') :
    baseFibreMap c π ρ (by rw [← RingHom.comp_assoc, hρ] :
        ρ.comp (ψ.comp (algebraMap Ab Ab')) = ψ'.comp (algebraMap Ab Ab')) ≫
      (baseFibreIso (Ab' := Ab') π c s ψ).hom =
    (baseFibreIso (Ab' := Ab') π c s ψ').hom ≫
      baseFibreMap (c.restrictAlg (Ab' := Ab') s) π ρ hρ := by
  refine pullback.hom_ext (f := π)
    (g := Spec.map (CommRingCat.ofHom ψ) ≫ (c.restrictAlg (Ab' := Ab') s).ι) ?_ ?_
  · show (_ ≫ _) ≫ baseFibreι (c.restrictAlg (Ab' := Ab') s) π ψ =
      (_ ≫ _) ≫ baseFibreι (c.restrictAlg (Ab' := Ab') s) π ψ
    simp only [Category.assoc, baseFibreIso_hom_ι, baseFibreMap_ι]
  · show (_ ≫ _) ≫ baseFibreπ (c.restrictAlg (Ab' := Ab') s) π ψ =
      (_ ≫ _) ≫ baseFibreπ (c.restrictAlg (Ab' := Ab') s) π ψ
    simp only [Category.assoc, baseFibreIso_hom_π, baseFibreMap_π, baseFibreIso_hom_π_assoc]

theorem ringFibreIso_square {R L : Type u} [CommRing R] [Field L] (φ : Ab' →+* R) (t : R →+* L) :
    (baseFibreIso (Ab' := Ab') π c s (t.comp φ)).hom ≫
      ringFibreMap (c.restrictAlg (Ab' := Ab') s) π φ t =
    ringFibreMap c π (φ.comp (algebraMap Ab Ab')) t ≫
      (ringFibreIso (Ab' := Ab') π c s φ).hom := by
  refine pullback.hom_ext (f := π)
    (g := Spec.map (CommRingCat.ofHom φ) ≫ (c.restrictAlg (Ab' := Ab') s).ι) ?_ ?_
  · simp only [Category.assoc, ringFibreMap_fst, ringFibreIso_hom_fst, baseFibreIso_hom_ι_assoc]
    exact baseFibreIso_hom_ι π c s (t.comp φ)
  · simp only [Category.assoc, ringFibreMap_snd, ringFibreIso_hom_snd, baseFibreIso_hom_π_assoc]
    rfl

/-- Transport of degree-zero classes along `T_{ψ ∘ ι} ≅ T_ψ`. -/
def fibreTransport {L : Type u} [Field L] (ψ : Ab' →+* L) :
    Multiplicative (picDegZero (baseFibreπ (c.restrictAlg (Ab' := Ab') s) π ψ)) ≃*
      Multiplicative (picDegZero (baseFibreπ c π (ψ.comp (algebraMap Ab Ab')))) :=
  picDegZeroEquiv (baseFibreIso (Ab' := Ab') π c s ψ) _ _ (baseFibreIso_hom_π π c s ψ)

theorem mem_restrict {L : Type u} [Field L] (ψ : Ab' →+* L) (x : T.picardGroup)
    (hx : pullbackPicardHom (baseFibreι (c.restrictAlg (Ab' := Ab') s) π ψ) x ∈
      picDegZero (baseFibreπ (c.restrictAlg (Ab' := Ab') s) π ψ)) :
    pullbackPicardHom (baseFibreι c π (ψ.comp (algebraMap Ab Ab'))) x ∈
      picDegZero (baseFibreπ c π (ψ.comp (algebraMap Ab Ab'))) := by
  rw [← baseFibreIso_hom_ι (Ab' := Ab') π c s ψ, pullbackPicardHom_comp_apply]
  exact (mem_picDegZero_pullback_iff (baseFibreIso (Ab' := Ab') π c s ψ).hom _ _
    (baseFibreIso_hom_π π c s ψ) _).2 hx

theorem fibreTransport_ofAdd {L : Type u} [Field L] (ψ : Ab' →+* L) (x : T.picardGroup)
    (hx : pullbackPicardHom (baseFibreι (c.restrictAlg (Ab' := Ab') s) π ψ) x ∈
      picDegZero (baseFibreπ (c.restrictAlg (Ab' := Ab') s) π ψ)) :
    fibreTransport π c s ψ (Multiplicative.ofAdd ⟨_, hx⟩) =
      Multiplicative.ofAdd ⟨_, mem_restrict π c s ψ x hx⟩ := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  show pullbackPicardHom (baseFibreIso (Ab' := Ab') π c s ψ).hom
    (pullbackPicardHom (baseFibreι (c.restrictAlg (Ab' := Ab') s) π ψ) x) = _
  rw [← pullbackPicardHom_comp_apply, baseFibreIso_hom_ι]
  rfl

theorem essFT_restrict (s : Ab) [IsLocalization.Away s Ab'] : EssFT (algebraMap Ab Ab') :=
  essFT_algebraMap_localization (Submonoid.powers s)

open KLOS.Descent (ptsPullback sectionsPullback ptsPullback_ofSection ptsPullback_map
  baseChangeOver)

variable {J : Over (Spec (CommRingCat.of Ab))} [GrpObj J]

/-- The restricted Abel–Jacobi map: `ptsPullback⁻¹ ∘ aj (ψ ∘ ι) ∘ fibreTransport`. -/
def ajR (M : ModelAJ c π J) {L : Type u} [Field L] (ψ : Ab' →+* L) (hψ : EssFT ψ) :
    Multiplicative (picDegZero (baseFibreπ (c.restrictAlg (Ab' := Ab') s) π ψ)) →*
      PtsAt (baseChangeOver (algebraMap Ab Ab') J) ψ :=
  (ptsPullback (algebraMap Ab Ab') J ψ).symm.toMonoidHom.comp
    ((M.aj (ψ.comp (algebraMap Ab Ab'))
        (essFT_comp _ ψ (essFT_restrict (Ab' := Ab') s) hψ)).comp
      (fibreTransport π c s ψ).toMonoidHom)

theorem ptsPullback_ajR (M : ModelAJ c π J) {L : Type u} [Field L] (ψ : Ab' →+* L)
    (hψ : EssFT ψ) (x) :
    ptsPullback (algebraMap Ab Ab') J ψ (ajR π c s M ψ hψ x) =
      M.aj (ψ.comp (algebraMap Ab Ab'))
        (essFT_comp _ ψ (essFT_restrict (Ab' := Ab') s) hψ) (fibreTransport π c s ψ x) :=
  (ptsPullback (algebraMap Ab Ab') J ψ).apply_symm_apply _

theorem ajR_spec (M : ModelAJ c π J) (x : T.picardGroup)
    (hall : ∀ {L : Type u} [Field L] (ψ : Ab' →+* L),
      pullbackPicardHom (baseFibreι (c.restrictAlg (Ab' := Ab') s) π ψ) x ∈
        picDegZero (baseFibreπ (c.restrictAlg (Ab' := Ab') s) π ψ))
    (t : Sections (baseChangeOver (algebraMap Ab Ab') J)) :
    PtsAt.ofSection (baseChangeOver (algebraMap Ab Ab') J) (algebraMap Ab' (FractionRing Ab')) t =
      ajR π c s M (algebraMap Ab' (FractionRing Ab')) (essFT_algebraMap_fractionRing _)
        (Multiplicative.ofAdd ⟨_, hall _⟩) →
    ∀ {L : Type u} [Field L] (ψ : Ab' →+* L) (hψ : EssFT ψ),
      PtsAt.ofSection (baseChangeOver (algebraMap Ab Ab') J) ψ t =
        ajR π c s M ψ hψ (Multiplicative.ofAdd ⟨_, hall ψ⟩) := by
    intro ht L _ ψ hψ
    have hxs : ∀ {L : Type u} [Field L] (t : Ab' →+* L),
        pullbackPicardHom (ringFibreMap c π (algebraMap Ab Ab') t)
          (pullbackPicardHom (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap Ab Ab')) ≫ c.ι)) x) ∈
        picDegZero (baseFibreπ c π (t.comp (algebraMap Ab Ab'))) := by
      intro L _ t
      rw [← pullbackPicardHom_comp_apply, ringFibreMap_fst]
      exact mem_restrict π c s t x (hall t)
    have e : ∀ {L : Type u} [Field L] (t : Ab' →+* L),
        (⟨_, hxs t⟩ : picDegZero (baseFibreπ c π (t.comp (algebraMap Ab Ab')))) =
          ⟨_, mem_restrict π c s t x (hall t)⟩ := by
      intro L _ t
      apply Subtype.ext
      show pullbackPicardHom (ringFibreMap c π (algebraMap Ab Ab') t)
          (pullbackPicardHom (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap Ab Ab')) ≫ c.ι)) x) = _
      rw [← pullbackPicardHom_comp_apply, ringFibreMap_fst]
    have ht' : PtsAt.ofSection (baseChangeOver (algebraMap Ab Ab') J)
        (algebraMap Ab' (FractionRing Ab')) t =
        ajR π c s M (algebraMap Ab' (FractionRing Ab')) (essFT_algebraMap_fractionRing _)
          (Multiplicative.ofAdd ⟨_, hall _⟩) := ht
    have key := M.aj_fam (S := Ab') (algebraMap Ab Ab') (essFT_restrict (Ab' := Ab') s)
      (pullbackPicardHom (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap Ab Ab')) ≫ c.ι)) x)
      (fun t => hxs t) (sectionsPullback (algebraMap Ab Ab') J t) ?_ ψ hψ
    · apply (ptsPullback (algebraMap Ab Ab') J ψ).injective
      show ptsPullback (algebraMap Ab Ab') J ψ _ = ptsPullback (algebraMap Ab Ab') J ψ (ajR π c s M ψ hψ _)
      rw [ptsPullback_ofSection, ptsPullback_ajR, fibreTransport_ofAdd, ← e]
      exact key
    · have h1 := congrArg (ptsPullback (algebraMap Ab Ab') J (algebraMap Ab' (FractionRing Ab'))) ht'
      rw [ptsPullback_ofSection, ptsPullback_ajR, fibreTransport_ofAdd, ← e] at h1
      exact h1

theorem ajR_fam (M : ModelAJ c π J) {S : Type u} [CommRing S] [IsDomain S] [IsRegularRing S]
    (φ : Ab' →+* S) (hφe : EssFT φ) (x : (ringFibre (c.restrictAlg (Ab' := Ab') s) π φ).picardGroup)
    (hx : ∀ {L : Type u} [Field L] (t : S →+* L),
      pullbackPicardHom (ringFibreMap (c.restrictAlg (Ab' := Ab') s) π φ t) x ∈
        picDegZero (baseFibreπ (c.restrictAlg (Ab' := Ab') s) π (t.comp φ)))
    (σ : PtsAt (baseChangeOver (algebraMap Ab Ab') J) φ) :
    PtsAt.map (baseChangeOver (algebraMap Ab Ab') J) (algebraMap S (FractionRing S)) rfl σ =
      ajR π c s M ((algebraMap S (FractionRing S)).comp φ)
        (essFT_comp φ _ hφe (essFT_algebraMap_fractionRing S))
        (Multiplicative.ofAdd ⟨_, hx (algebraMap S (FractionRing S))⟩) →
    ∀ {L : Type u} [Field L] (t : S →+* L) (ht : EssFT t),
      PtsAt.map (baseChangeOver (algebraMap Ab Ab') J) t rfl σ =
        ajR π c s M (t.comp φ) (essFT_comp φ t hφe ht) (Multiplicative.ofAdd ⟨_, hx t⟩) := by
    intro hσ L _ t ht
    have e : ∀ {L : Type u} [Field L] (t : S →+* L),
        pullbackPicardHom (ringFibreMap c π (φ.comp (algebraMap Ab Ab')) t)
          (pullbackPicardHom (ringFibreIso (Ab' := Ab') π c s φ).hom x) =
        pullbackPicardHom (baseFibreIso (Ab' := Ab') π c s (t.comp φ)).hom
          (pullbackPicardHom (ringFibreMap (c.restrictAlg (Ab' := Ab') s) π φ t) x) := by
      intro L _ t
      rw [← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply,
        ringFibreIso_square]
    have hx' : ∀ {L : Type u} [Field L] (t : S →+* L),
        pullbackPicardHom (ringFibreMap c π (φ.comp (algebraMap Ab Ab')) t)
          (pullbackPicardHom (ringFibreIso (Ab' := Ab') π c s φ).hom x) ∈
        picDegZero (baseFibreπ c π (t.comp (φ.comp (algebraMap Ab Ab')))) := by
      intro L _ t
      rw [e]
      exact (Multiplicative.toAdd (fibreTransport π c s (t.comp φ)
        (Multiplicative.ofAdd ⟨_, hx t⟩))).2
    have hT : ∀ {L : Type u} [Field L] (t : S →+* L),
        fibreTransport π c s (t.comp φ) (Multiplicative.ofAdd ⟨_, hx t⟩) =
          Multiplicative.ofAdd ⟨_, hx' t⟩ := by
      intro L _ t
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      exact (e t).symm
    have key := M.aj_fam (φ.comp (algebraMap Ab Ab'))
      (essFT_comp _ φ (essFT_restrict (Ab' := Ab') s) hφe)
      (pullbackPicardHom (ringFibreIso (Ab' := Ab') π c s φ).hom x)
      (fun t => hx' t) (ptsPullback (algebraMap Ab Ab') J φ σ) ?_ t ht
    · apply (ptsPullback (algebraMap Ab Ab') J (t.comp φ)).injective
      show ptsPullback (algebraMap Ab Ab') J (t.comp φ) _ =
        ptsPullback (algebraMap Ab Ab') J (t.comp φ) (ajR π c s M (t.comp φ) _ _)
      rw [ptsPullback_map (algebraMap Ab Ab') J φ (t.comp φ) t rfl, ptsPullback_ajR, hT]
      exact key
    · have hσ' : PtsAt.map (baseChangeOver (algebraMap Ab Ab') J)
          (algebraMap S (FractionRing S)) rfl σ =
          ajR π c s M ((algebraMap S (FractionRing S)).comp φ)
            (essFT_comp φ _ hφe (essFT_algebraMap_fractionRing S))
            (Multiplicative.ofAdd ⟨_, hx (algebraMap S (FractionRing S))⟩) := hσ
      have h1 := congrArg (ptsPullback (algebraMap Ab Ab') J
        ((algebraMap S (FractionRing S)).comp φ)) hσ'
      rw [ptsPullback_map (algebraMap Ab Ab') J φ _ (algebraMap S (FractionRing S)) rfl,
        ptsPullback_ajR, hT] at h1
      exact h1

/-- **Restriction of a model of Abel–Jacobi maps** along `Spec Ab' ⊆ Spec Ab`. -/
def ModelAJ.restrict (M : ModelAJ c π J) :
    ModelAJ (c.restrictAlg (Ab' := Ab') s) π (baseChangeOver (algebraMap Ab Ab') J) where
  aj := fun ψ hψ => ajR π c s M ψ hψ
  aj_injective := by
    intro L _ ψ hψ a b hab
    have hab' : ajR π c s M ψ hψ a = ajR π c s M ψ hψ b := hab
    have := congrArg (ptsPullback (algebraMap Ab Ab') J ψ) hab'
    rw [ptsPullback_ajR, ptsPullback_ajR] at this
    exact (fibreTransport π c s ψ).injective (M.aj_injective _ _ this)
  aj_surjective := by
    intro L _ ψ hψ ⟨σ, hσ⟩ y
    have hσ' : (σ ≫ (baseFibreIso (Ab' := Ab') π c s ψ).inv) ≫
        baseFibreπ c π (ψ.comp (algebraMap Ab Ab')) = 𝟙 _ := by
      rw [Category.assoc, ← baseFibreIso_hom_π (Ab' := Ab') π c s ψ, Iso.inv_hom_id_assoc]
      exact hσ
    obtain ⟨z, hz⟩ := M.aj_surjective (ψ.comp (algebraMap Ab Ab'))
      (essFT_comp _ ψ (essFT_restrict (Ab' := Ab') s) hψ) ⟨_, hσ'⟩
      (ptsPullback (algebraMap Ab Ab') J ψ y)
    refine ⟨(fibreTransport π c s ψ).symm z, ?_⟩
    apply (ptsPullback (algebraMap Ab Ab') J ψ).injective
    show ptsPullback (algebraMap Ab Ab') J ψ (ajR π c s M ψ hψ _) = _
    rw [ptsPullback_ajR, MulEquiv.apply_symm_apply]
    exact hz
  aj_spec := fun x hall t => ajR_spec π c s M x hall t
  aj_natural := by
    intro L L' _ _ ψ hψ ρ ψ' hψ' hρ x x' hx
    apply (ptsPullback (algebraMap Ab Ab') J ψ').injective
    show ptsPullback (algebraMap Ab Ab') J ψ' (ajR π c s M ψ' hψ' _) =
      ptsPullback (algebraMap Ab Ab') J ψ' (PtsAt.map _ ρ hρ (ajR π c s M ψ hψ _))
    rw [ptsPullback_map (algebraMap Ab Ab') J ψ ψ' ρ hρ, ptsPullback_ajR, ptsPullback_ajR]
    refine M.aj_natural (ψ.comp (algebraMap Ab Ab'))
      (essFT_comp _ ψ (essFT_restrict (Ab' := Ab') s) hψ) ρ (ψ'.comp (algebraMap Ab Ab'))
      (essFT_comp _ ψ' (essFT_restrict (Ab' := Ab') s) hψ')
      (by rw [← RingHom.comp_assoc, hρ])
      (Multiplicative.toAdd (fibreTransport π c s ψ (Multiplicative.ofAdd x)))
      (Multiplicative.toAdd (fibreTransport π c s ψ' (Multiplicative.ofAdd x'))) ?_
    show pullbackPicardHom (baseFibreMap c π ρ _)
        (pullbackPicardHom (baseFibreIso (Ab' := Ab') π c s ψ).hom (x : (baseFibre _ π ψ).picardGroup)) =
      pullbackPicardHom (baseFibreIso (Ab' := Ab') π c s ψ').hom (x' : (baseFibre _ π ψ').picardGroup)
    rw [← hx, ← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply,
      baseFibreIso_square π c s ρ hρ]
  aj_fam := fun φ hφe x hx σ => ajR_fam π c s M φ hφe x hx σ

end ModelRestrict

section ModelHoms

variable (h : GSetting k Cb U T cb j π) [IsAlgClosed k]
  [SmoothOfRelativeDimension 1 π] [Flat π] [IsProper π]

/-- **Restriction of the Abel–Jacobi model** (sub-lemma `G-a-model`): the model `M` of Abel–Jacobi
maps of `R` restricts to a model `M'` of the restricted relative Jacobian `R.restrictAlg`, still
linked to `Φ'`.  (Define `aj' ψ := ptsPullback⁻¹ ∘ aj (ψ ∘ ι)` transported along the identification
`T_ψ (chart c') = T_{ψ ∘ ι} (chart c)` of the fibres; `aj_spec`/`aj_fam` follow from `aj_fam` of `M`
with `S := Ab'`.) -/
theorem ModelAJ.exists_restrictAlg (hfp : FinitePresentation π) {c : Chart (j ≫ cb) Ab}
    (R : RelJacobian h c) (M : ModelAJ c π R.J) (hlink : KLOS.Descent.G.PhiLink h c R M)
    (s : Ab) [IsLocalization.Away s Ab'] :
    ∃ M' : ModelAJ (c.restrictAlg (Ab' := Ab') s) π (R.restrictAlg h hfp s).J,
      KLOS.Descent.G.PhiLink h (c.restrictAlg (Ab' := Ab') s) (R.restrictAlg h hfp s) M' := by
  refine ⟨ModelAJ.restrict π c s M, ?_⟩
  intro L _ ψ hψ x hx
  have hmem : (x : T.picardGroup) ∈ degZero c π := by
    rw [← degZero_restrictAlg (Ab' := Ab') hfp c s]; exact x.2
  have hΦ : (R.restrictAlg h hfp s).Φ (Multiplicative.ofAdd x) =
      KLOS.Descent.sectionsRestrict (algebraMap Ab Ab') R.J
        (R.Φ (Multiplicative.ofAdd ⟨x.1, hmem⟩)) := rfl
  apply (KLOS.Descent.ptsPullback (algebraMap Ab Ab') R.J ψ).injective
  show KLOS.Descent.ptsPullback (algebraMap Ab Ab') R.J ψ (PtsAt.ofSection _ ψ
      ((R.restrictAlg h hfp s).Φ (Multiplicative.ofAdd x))) =
    KLOS.Descent.ptsPullback (algebraMap Ab Ab') R.J ψ (ajR π c s M ψ hψ _)
  rw [hΦ, KLOS.Descent.ptsPullback_ofSection_sectionsRestrict, ptsPullback_ajR,
    fibreTransport_ofAdd π c s ψ x.1 hx]
  exact hlink (ψ.comp (algebraMap Ab Ab')) _ ⟨x.1, hmem⟩ _

end ModelHoms

end Chart

end KLOS.Neron.Spec.G

namespace KLOS.Descent

section SectionsNat

variable {A A' : Type u} [CommRing A] [CommRing A'] (ι : A →+* A')

/-- Naturality of the base-change adjunction on sections. -/
theorem sectionsPullback_comp_map {X Y : Over (Spec (CommRingCat.of A))} [GrpObj X] [GrpObj Y]
    (f : X ⟶ Y) (a : Sections (baseChangeOver ι X)) :
    sectionsPullback ι Y (a ≫ (Over.pullback (Spec.map (CommRingCat.ofHom ι))).map f) =
      sectionsPullback ι X a ≫ f := by
  simp [sectionsPullback, pullbackHomEquiv, precompIsoEquiv,
    Adjunction.homEquiv_naturality_right_symm]

/-- Naturality of `sectionsRestrict` in the group scheme. -/
theorem sectionsRestrict_comp_map {X Y : Over (Spec (CommRingCat.of A))} [GrpObj X] [GrpObj Y]
    (f : X ⟶ Y) (s : Sections X) :
    sectionsRestrict ι X s ≫ (Over.pullback (Spec.map (CommRingCat.ofHom ι))).map f =
      sectionsRestrict ι Y (s ≫ f) := by
  apply (sectionsPullback ι Y).injective
  rw [sectionsPullback_comp_map]
  have h : ∀ (Z : Over (Spec (CommRingCat.of A))) [GrpObj Z] (t : Sections Z),
      sectionsPullback ι Z (sectionsRestrict ι Z t) = PtsAt.ofSection Z ι t := fun Z _ t =>
    (sectionsPullback ι Z).apply_symm_apply _
  rw [h, h]
  simp [PtsAt.ofSection]

end SectionsNat

section SectionsFrac

/-- Restriction of sections along an inclusion of Dedekind-type domains with the same fraction
field is bijective for an abelian scheme. -/
theorem sectionsRestrict_bijective_of_isFractionRing {B B' K : Type u} [CommRing B] [CommRing B']
    [Field K] [IsDomain B] [IsDomain B'] [Algebra B B'] [Algebra B K] [Algebra B' K]
    [IsScalarTower B B' K] [IsFractionRing B K] [IsFractionRing B' K]
    [IsNoetherianRing B] [IsIntegrallyClosed B] [Ring.KrullDimLE 1 B]
    [IsNoetherianRing B'] [IsIntegrallyClosed B'] [Ring.KrullDimLE 1 B']
    (J : Over (Spec (CommRingCat.of B))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] :
    Function.Bijective (sectionsRestrict (algebraMap B B') J) := by
  letI := KLOS.Descent.pullback_isCommMonObj (Spec.map (CommRingCat.ofHom (algebraMap B B'))) J
  haveI := KLOS.Descent.isAbelianScheme_pullback
    (Spec.map (CommRingCat.ofHom (algebraMap B B'))) J
  have h1 := E123.sections_bijective_of_dim_le_one B K J
  have h2 := E123.sections_bijective_of_dim_le_one B' K (baseChangeOver (algebraMap B B') J)
  have hK : (algebraMap B' K).comp (algebraMap B B') = algebraMap B K := by
    ext x; exact (IsScalarTower.algebraMap_apply B B' K x).symm
  have hc : ∀ x, (ptsPullback (algebraMap B B') J (algebraMap B' K)
      (PtsAt.ofSection (baseChangeOver (algebraMap B B') J) (algebraMap B' K)
        (sectionsRestrict (algebraMap B B') J x))) =
      (PtsAt.ofSection J ((algebraMap B' K).comp (algebraMap B B')) x) := fun x =>
    ptsPullback_ofSection_sectionsRestrict _ J _ x
  have h3 : Function.Bijective (PtsAt.ofSection J ((algebraMap B' K).comp (algebraMap B B')) :
      Sections J → _) := by
    rw [hK]; exact h1
  have h4 : Function.Bijective (fun x => ptsPullback (algebraMap B B') J (algebraMap B' K)
      (PtsAt.ofSection (baseChangeOver (algebraMap B B') J) (algebraMap B' K)
        (sectionsRestrict (algebraMap B B') J x))) := by
    have : (fun x => ptsPullback (algebraMap B B') J (algebraMap B' K)
      (PtsAt.ofSection (baseChangeOver (algebraMap B B') J) (algebraMap B' K)
        (sectionsRestrict (algebraMap B B') J x))) =
        PtsAt.ofSection J ((algebraMap B' K).comp (algebraMap B B')) := funext hc
    rw [this]; exact h3
  have h5 : Function.Bijective (ptsPullback (algebraMap B B') J (algebraMap B' K)) :=
    (ptsPullback (algebraMap B B') J (algebraMap B' K)).bijective
  have h6 : Function.Bijective ((PtsAt.ofSection (baseChangeOver (algebraMap B B') J)
      (algebraMap B' K)) ∘ sectionsRestrict (algebraMap B B') J) :=
    (Function.Bijective.of_comp_iff' h5 _).1 h4
  exact (Function.Bijective.of_comp_iff' h2 _).1 h6

end SectionsFrac

section Homs

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
  (J : Over (Spec (CommRingCat.of A))) [GrpObj J] (g g' : A)
  [Algebra (Localization.Away g) (Localization.Away g')]
  [IsScalarTower A (Localization.Away g) (Localization.Away g')]
  [IsScalarTower k (Localization.Away g) (Localization.Away g')]
  [IsDomain (Localization.Away g)] [IsDomain (Localization.Away g')]

include k in
/-- **Base change of the homomorphisms `φ, ψ`** (sub-lemma `G-a-homs`): the base change along
`A_g → A_{g'}` of `φ : R ⟶ J|_{A_g}` gives a homomorphism `ι^*R ⟶ J|_{A_{g'}}` via the
identification `J|_{A_{g'}} ≅ ι^* (J|_{A_g})` (`BaseData.ofTower` of `locBaseData g`, `locBaseData g'`),
and quasi-surjectivity on sections is inherited: a section `y'` of `J` over `A_{g'}` extends to `A_g`
(both are regular domains of dimension `≤ 1` and sections of the abelian scheme `J` are the `K`-points,
`E123.sections_bijective_of_dim_le_one`), so `y'^m` is the restriction of some `x ≫ φ`. -/
theorem exists_pullback_homs [IsCommMonObj J] [IsAbelianScheme J] [Algebra.Smooth k A]
    [Ring.KrullDimLE 1 A]
    (R : Over (Spec (CommRingCat.of (Localization.Away g)))) [GrpObj R]
    (φ : R ⟶ Jloc g J) [IsMonHom φ] (m : ℕ)
    (hqs : ∀ y : Sections (Jloc g J), ∃ x : Sections R, x ≫ φ = y ^ m) :
    ∃ (φ' : baseChangeOver (algebraMap (Localization.Away g) (Localization.Away g')) R ⟶
        Jloc g' J), IsMonHom φ' ∧
      ∀ y : Sections (Jloc g' J), ∃ x : Sections
        (baseChangeOver (algebraMap (Localization.Away g) (Localization.Away g')) R), x ≫ φ' = y ^ m := by
  classical
  let ρ : Localization.Away g →ₐ[k] Localization.Away g' := IsScalarTower.toAlgHom k _ _
  have hcomp : ρ.comp (IsScalarTower.toAlgHom k A (Localization.Away g)) =
      IsScalarTower.toAlgHom k A (Localization.Away g') :=
    AlgHom.ext fun x => (IsScalarTower.algebraMap_apply A (Localization.Away g)
      (Localization.Away g') x).symm
  obtain ⟨D13, -⟩ := BaseData.exists_cast hcomp.symm (locBaseData (k := k) g' J)
  let Dρ : BaseData ρ (Jloc g J) (Jloc g' J) := (locBaseData (k := k) g J).ofTower D13
  haveI : IsMonHom Dρ.e.hom := Dρ.isMonHom
  haveI : IsMonHom Dρ.e.inv := inferInstance
  haveI hFφ : IsMonHom ((Over.pullback (specMap ρ)).map φ) := KLOS.AV.isMonHom_pullback_map _ φ
  have t1 : IsMonHom ((Over.pullback (specMap ρ)).map φ ≫ Dρ.e.inv) :=
    instIsMonHomComp ((Over.pullback (specMap ρ)).map φ) Dρ.e.inv
  refine ⟨(Over.pullback (specMap ρ)).map φ ≫ Dρ.e.inv, t1, fun y => ?_⟩
  -- Both `A_g` and `A_{g'}` sit inside `K = Frac A`; sections of `J` over either are `K`-points.
  have hne : ∀ h : A, IsDomain (Localization.Away h) → h ≠ 0 := by
    intro h _ rfl
    have := IsLocalization.map_units (Localization.Away (0 : A)) (⟨0, Submonoid.mem_powers 0⟩ : Submonoid.powers (0 : A))
    change IsUnit (algebraMap A (Localization.Away (0 : A)) 0) at this
    rw [map_zero, isUnit_zero_iff] at this
    exact zero_ne_one this
  have hg := hne g inferInstance
  have hg' := hne g' inferInstance
  haveI : Algebra.FiniteType k A := inferInstance
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : IsRegularRing A := Stacks.Smooth.RegularRingAscent.isRegularRing_of_formallySmooth k A
  letI algB : Algebra (Localization.Away g) (FractionRing A) :=
    (IsLocalization.lift (M := Submonoid.powers g) (S := Localization.Away g)
      (g := algebraMap A (FractionRing A)) (fun y => IsLocalization.map_units (FractionRing A)
        ⟨y.1, powers_le_nonZeroDivisors_of_noZeroDivisors hg y.2⟩)).toAlgebra
  letI algB' : Algebra (Localization.Away g') (FractionRing A) :=
    (IsLocalization.lift (M := Submonoid.powers g') (S := Localization.Away g')
      (g := algebraMap A (FractionRing A)) (fun y => IsLocalization.map_units (FractionRing A)
        ⟨y.1, powers_le_nonZeroDivisors_of_noZeroDivisors hg' y.2⟩)).toAlgebra
  haveI tB : IsScalarTower A (Localization.Away g) (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq _ _).symm
  haveI tB' : IsScalarTower A (Localization.Away g') (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq _ _).symm
  haveI tBB : IsScalarTower (Localization.Away g) (Localization.Away g') (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      have : (algebraMap (Localization.Away g) (FractionRing A)) =
          (algebraMap (Localization.Away g') (FractionRing A)).comp
            (algebraMap (Localization.Away g) (Localization.Away g')) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers g)
        ext a
        simp only [RingHom.comp_apply]
        rw [← IsScalarTower.algebraMap_apply A (Localization.Away g) (FractionRing A),
          ← IsScalarTower.algebraMap_apply A (Localization.Away g) (Localization.Away g'),
          ← IsScalarTower.algebraMap_apply A (Localization.Away g') (FractionRing A)]
      exact congrFun (congrArg DFunLike.coe this) x
  haveI fB : IsFractionRing (Localization.Away g) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers g) _ _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  haveI fB' : IsFractionRing (Localization.Away g') (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers g') _ _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hg')
  haveI : IsNoetherianRing (Localization.Away g) :=
    IsLocalization.isNoetherianRing (Submonoid.powers g) _ inferInstance
  haveI : IsNoetherianRing (Localization.Away g') :=
    IsLocalization.isNoetherianRing (Submonoid.powers g') _ inferInstance
  haveI : IsRegularRing (Localization.Away g) :=
    KLOS.Neron.Spec.G.isRegularRing_of_isLocalization_gbase A (Submonoid.powers g) _
  haveI : IsRegularRing (Localization.Away g') :=
    KLOS.Neron.Spec.G.isRegularRing_of_isLocalization_gbase A (Submonoid.powers g') _
  haveI : IsIntegrallyClosed (Localization.Away g) := IsRegularRing.isIntegrallyClosed _
  haveI : IsIntegrallyClosed (Localization.Away g') := IsRegularRing.isIntegrallyClosed _
  haveI : Ring.KrullDimLE 1 (Localization.Away g) := E123.krullDimLE_one_away g
  haveI : Ring.KrullDimLE 1 (Localization.Away g') := E123.krullDimLE_one_away g'
  letI : IsCommMonObj (Jloc g J) := KLOS.Descent.pullback_isCommMonObj (locMap g) J
  haveI : IsAbelianScheme (Jloc g J) := isAbelianScheme_Jloc g J
  have hbij := sectionsRestrict_bijective_of_isFractionRing (B := Localization.Away g)
    (B' := Localization.Away g') (K := FractionRing A) (Jloc g J)
  set ι := algebraMap (Localization.Away g) (Localization.Away g') with hι
  let F := Over.pullback (Spec.map (CommRingCat.ofHom ι))
  obtain ⟨y₀, hy₀⟩ := hbij.2 (y ≫ Dρ.e.hom)
  obtain ⟨x₀, hx₀⟩ := hqs y₀
  refine ⟨sectionsRestrict ι R x₀, ?_⟩
  have hpow : ∀ (Z : Over (Spec (CommRingCat.of (Localization.Away g')))) [GrpObj Z]
      (W : Over (Spec (CommRingCat.of (Localization.Away g')))) [GrpObj W] (f : Z ⟶ W)
      [IsMonHom f] (s : Sections Z) (n : ℕ), (s ^ n) ≫ f = (s ≫ f) ^ n := by
    intro Z _ W _ f _ s n
    exact map_pow (IsMonHom.monoidHom f (𝟙_ _)) s n
  calc sectionsRestrict ι R x₀ ≫ (F.map φ ≫ Dρ.e.inv)
      = (sectionsRestrict ι R x₀ ≫ F.map φ) ≫ Dρ.e.inv := (Category.assoc _ _ _).symm
    _ = sectionsRestrict ι (Jloc g J) (x₀ ≫ φ) ≫ Dρ.e.inv := by
        rw [sectionsRestrict_comp_map]
    _ = ((y ≫ Dρ.e.hom) ^ m) ≫ Dρ.e.inv := by
        rw [hx₀, map_pow, hy₀]
        rfl
    _ = ((y ≫ Dρ.e.hom) ≫ Dρ.e.inv) ^ m := hpow _ _ _ _ _
    _ = y ^ m := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Homs

section Assembly

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {J : Over (Spec (CommRingCat.of A))} [GrpObj J]

/-- If `s ≠ 0` and `Ab'` is the localisation of a generalised base `Ab` at `s`, then `Ab'` is a
generalised base. -/
theorem isGBase_of_isLocalization_away {Ab Ab' : Type u} [CommRing Ab] [CommRing Ab']
    [Algebra k Ab] [Algebra k Ab'] [Algebra Ab Ab'] [IsScalarTower k Ab Ab'] [IsGBase k Ab]
    (s : Ab) (hs : s ≠ 0) [IsLocalization.Away s Ab'] : IsGBase k Ab' := by
  haveI : IsDomain Ab' := IsLocalization.isDomain_of_le_nonZeroDivisors (R := Ab) (S := Ab') (M := Submonoid.powers s)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  haveI : IsRegularRing Ab' :=
    KLOS.Neron.Spec.G.isRegularRing_of_isLocalization_gbase Ab (Submonoid.powers s) Ab'
  haveI : Algebra.FiniteType Ab Ab' :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers s) Ab'
  exact ⟨inferInstance, inferInstance, Algebra.FiniteType.trans (S := Ab) inferInstance inferInstance⟩

/-- **G-a, restriction step**: a `RelJacCover` can be restricted to a smaller
basic open `Spec A_{g a} ⊆ Spec A_g`: there is another cover `X'` (same `J`) and a `k`-algebra map
`ρ : A_g → A_{g'}` which is a localisation at (the image of) `a`, together with an identification
`X'.R.J ≅ ρ^* X.R.J` of group schemes.

Assembled from `RelJacobian.restrictAlg` (with `restrictAlg_picEmbedding`),
`ModelAJ.exists_restrictAlg`, `exists_pullback_homs`, `isLocalization_away_awayMul`. -/
theorem RelJacCover.restrict_away' [IsAlgClosed k] [CharZero k] [IsDomain A]
    [IsCommMonObj J] [IsAbelianScheme J] [Algebra.Smooth k A] [Ring.KrullDimLE 1 A]
    (X : RelJacCover k J) (a : A) (ha : a ≠ 0) :
    ∃ (X' : RelJacCover k J) (ρ : Localization.Away X.g →ₐ[k] Localization.Away X'.g),
      Function.Injective ρ ∧ IsUnit (ρ (algebraMap A _ a)) ∧
      (∀ y : Localization.Away X'.g, ∃ (x : Localization.Away X.g) (n : ℕ),
        y * (ρ (algebraMap A _ a)) ^ n = ρ x) ∧
      Nonempty (BaseData ρ X.R.J X'.R.J) := by
  classical
  have hg' : X.g * a ≠ 0 := mul_ne_zero X.hg ha
  haveI : IsDomain (Localization.Away X.g) := isDomain_away X.hg
  haveI : IsDomain (Localization.Away (X.g * a)) := isDomain_away hg'
  letI : Algebra (Localization.Away X.g) (Localization.Away (X.g * a)) :=
    (awayMulMap X.g a).toAlgebra
  haveI : IsScalarTower A (Localization.Away X.g) (Localization.Away (X.g * a)) :=
    IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun (awayMulMap_comp X.g a) x).symm
  haveI : IsScalarTower k (Localization.Away X.g) (Localization.Away (X.g * a)) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k A (Localization.Away (X.g * a)),
        IsScalarTower.algebraMap_apply k A (Localization.Away X.g),
        IsScalarTower.algebraMap_apply A (Localization.Away X.g) (Localization.Away (X.g * a))]
  haveI hloc := isLocalization_away_awayMul X.g a ha
  set s : Localization.Away X.g := algebraMap A (Localization.Away X.g) a with hs
  have hs0 : s ≠ 0 := fun h0 => ha (injective_algebraMap_away X.hg (by rw [← hs, h0, map_zero]))
  haveI : IsGBase k (Localization.Away (X.g * a)) := isGBase_of_isLocalization_away s hs0
  haveI : IsDomain A := inferInstance
  have hprop : IsProper X.π := isProper_of_isProjectiveMorphism X.π X.h.projective
  haveI := X.h.smooth
  haveI : IsProper X.π := hprop
  haveI : Smooth X.π := SmoothOfRelativeDimension.smooth 1 X.π
  haveI : Flat X.π := inferInstance
  haveI : IsSeparated X.π := inferInstance
  haveI : QuasiSeparated X.π := IsSeparated.instQuasiSeparated X.π
  have hfp : FinitePresentation X.π := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨M', hlink'⟩ := KLOS.Neron.Spec.G.ModelAJ.exists_restrictAlg (Ab' := Localization.Away (X.g * a)) X.h hfp X.R X.M X.hlink s
  obtain ⟨φ', hφ', hqs'⟩ := exists_pullback_homs (k := k) J X.g (X.g * a) X.R.J X.φ X.m X.hqs
  let X' : RelJacCover k J :=
    { g := X.g * a
      hg := hg'
      Cb := X.Cb
      U := X.U
      T := X.T
      cb := X.cb
      j := X.j
      π := X.π
      h := X.h
      c := X.c.restrictAlg (Ab' := Localization.Away (X.g * a)) s
      σ := X.σ
      hσ := X.hσ
      R := X.R.restrictAlg (Ab' := Localization.Away (X.g * a)) X.h hfp s
      M := M'
      hlink := hlink'
      φ := φ'
      hφ := hφ'
      m := X.m
      hm := X.hm
      hqs := hqs' }
  refine ⟨X', IsScalarTower.toAlgHom k _ _, ?_, ?_, ?_, ?_⟩
  · exact KLOS.Neron.Spec.G.algebraMap_injective_of_away (k₀ := k) s
  · show IsUnit (algebraMap (Localization.Away X.g) (Localization.Away (X.g * a)) s)
    rw [hs, ← IsScalarTower.algebraMap_apply A (Localization.Away X.g) (Localization.Away (X.g * a))]
    have h1 : IsUnit (algebraMap A (Localization.Away (X.g * a)) (X.g * a)) :=
      IsLocalization.Away.algebraMap_isUnit (X.g * a)
    rw [map_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  · intro y
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers s) y
    exact ⟨x, n, by simpa using hx⟩
  · exact ⟨⟨Iso.refl _, (inferInstance : IsMonHom (𝟙 X'.R.J))⟩⟩


end Assembly

end KLOS.Descent

end
