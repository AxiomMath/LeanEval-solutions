module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSpreadAux
public import StacksFrontier.AlgebraicGeometry.DeRham.HodgeSpreadingOut.FiniteTypeModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadShrink
public import StacksFrontier.RingTheory.Nagata.FiniteType
public import StacksFrontier.RingTheory.Nagata.Universes
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.SmoothEquidimensionalOverField
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents
public import StacksFrontier.RingTheory.Nagata.Examples
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective

set_option maxSynthPendingDepth 3

/-!
# Spreading out a smooth projective curve: the model (`exists_spread_model`)

`C/K'` is a smooth projective geometrically irreducible curve, `K' = Frac Ab0`.  We spread `C` to a
projective family over some `Ab0_s` (`exists_projective_spread`, sorried limit argument), shrink so
that it is smooth of relative dimension `1` with geometrically connected fibres
(`exists_away_smooth_geomConnected`, sorried), and transport to every localization at a multiple of `s`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron

universe u

namespace KLOS.Descent.E123

/-- **Spreading the projective curve.**  Sorried leaf (EGA IV 8.8/8.10, Stacks 01ZM; in the
corpus `KLOS.Lsim.exists_projective_stageModel` for a general cofiltered system of affine schemes):
`C ↪ ℙ^N_{K'}`, spread over a finitely generated subring of `K'` (`affineStageCone`), then take `s`
a common denominator of the generators (as `K' = Frac Ab0`) and base change.  No smoothness or
connectedness is claimed. -/
theorem exists_projective_spread (K' : Type u) [Field K']
    (Ab0 : Type u) [CommRing Ab0] [IsDomain Ab0] [Algebra Ab0 K'] [IsFractionRing Ab0 K']
    (C : Scheme.{u}) (f : C ⟶ Spec (.of K')) [IsProjectiveVariety K' f] :
    ∃ (s : Ab0) (_ : s ≠ 0), ∀ (Ab : Type u) [CommRing Ab] [Algebra Ab0 Ab]
      [IsLocalization.Away s Ab] [Algebra Ab K'] [IsScalarTower Ab0 Ab K'],
      ∃ (T : Scheme.{u}) (π : T ⟶ Spec (CommRingCat.of Ab))
        (e : pullback π (Spec.map (CommRingCat.ofHom (algebraMap Ab K'))) ≅ C),
        IsProjectiveMorphism π ∧ e.hom ≫ f = pullback.snd _ _ := by
  classical
  have hproj : IsProjectiveMorphism f := IsProjectiveVariety.isProjective (k := K') (f := f)
  have hp : IsProper f := isProper_of_isProjectiveMorphism f hproj
  have hfp : FinitePresentation f := by
    have : LocallyOfFiniteType f := inferInstance
    have : IsLocallyNoetherian (Spec (CommRingCat.of K')) := inferInstance
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨j, Xi, fi, g, hproj', hpb⟩ := KLOS.Lsim.exists_projective_stageModel
    (specAdjoinFinsetDiagram Γ(Spec (CommRingCat.of K'), ⊤)) (affineStageCone (Spec (CommRingCat.of K')))
    (isLimit_affineStageCone _) f hfp hproj
  rw [HodgeSpreadingOut.affineStageCone_π_app_spec] at hpb
  set F : Finset Γ(Spec (CommRingCat.of K'), ⊤) := j.unop with hF
  let ι := (Scheme.ΓSpecIso (CommRingCat.of K')).hom.hom
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors Ab0)
    (F.image ι)
  refine ⟨(b : Ab0), nonZeroDivisors.coe_ne_zero b, ?_⟩
  intro Ab _ _ _ _ _
  have hbU : IsUnit (algebraMap Ab0 Ab (b : Ab0)) := IsLocalization.Away.algebraMap_isUnit _
  have hinj : Function.Injective (algebraMap Ab K') := by
    have hb0 : (b : Ab0) ≠ 0 := nonZeroDivisors.coe_ne_zero b
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hac⟩ := IsLocalization.surj (Submonoid.powers (b : Ab0)) x
    have h1 : algebraMap Ab0 K' ((b : Ab0) ^ k) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Ab0 K')).2 (pow_ne_zero _ hb0)
    have h2 : algebraMap Ab0 K' a = 0 := by
      have := congrArg (algebraMap Ab K') hac
      simp only [map_mul, hx, zero_mul, ← IsScalarTower.algebraMap_apply] at this
      exact this.symm
    have ha : a = 0 := (map_eq_zero_iff _ (IsFractionRing.injective Ab0 K')).1 h2
    have : x * algebraMap Ab0 Ab ((b : Ab0) ^ k) = 0 := by rw [hac, ha, map_zero]
    exact (IsLocalization.map_units Ab
      (⟨(b : Ab0) ^ k, k, rfl⟩ : Submonoid.powers (b : Ab0))).mul_left_eq_zero.1 this
  -- the generators lie in the image of `Ab`
  have hgen : ∀ y ∈ F, ι y ∈ (algebraMap Ab K').range := by
    intro y hy
    obtain ⟨a, ha⟩ := hb (ι y) (Finset.mem_image_of_mem _ hy)
    refine ⟨algebraMap Ab0 Ab a * ↑hbU.unit⁻¹, ?_⟩
    rw [map_mul, ← IsScalarTower.algebraMap_apply]
    have hu : algebraMap Ab K' ↑hbU.unit⁻¹ * algebraMap Ab0 K' (b : Ab0) = 1 := by
      rw [IsScalarTower.algebraMap_apply Ab0 Ab K' b, ← map_mul]
      have : (↑hbU.unit⁻¹ : Ab) * algebraMap Ab0 Ab (b : Ab0) = 1 := by
        exact (congrArg (fun z => (↑hbU.unit⁻¹ : Ab) * z) hbU.unit_spec.symm).trans (Units.inv_mul _)
      rw [this, map_one]
    have hA : algebraMap Ab0 K' a = algebraMap Ab0 K' (b : Ab0) * ι y := by
      rw [ha, Algebra.smul_def]
    rw [hA]; linear_combination (ι y) * hu
  have hall : ∀ x : Algebra.adjoin ℤ (F : Set Γ(Spec (CommRingCat.of K'), ⊤)),
      ι x.1 ∈ (algebraMap Ab K').range := by
    rintro ⟨x, hx⟩
    show ι x ∈ _
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact hgen y hy
    | algebraMap n =>
      rw [show algebraMap ℤ Γ(Spec (CommRingCat.of K'), ⊤) n = (n : Γ(Spec (CommRingCat.of K'), ⊤))
        from map_intCast _ n, map_intCast]
      exact intCast_mem _ n
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let φ : Algebra.adjoin ℤ (F : Set Γ(Spec (CommRingCat.of K'), ⊤)) →+* K' :=
    ι.comp (Subalgebra.val _).toRingHom
  let e : Ab ≃+* (algebraMap Ab K').range := RingEquiv.ofBijective (algebraMap Ab K').rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let ρ : Algebra.adjoin ℤ (F : Set Γ(Spec (CommRingCat.of K'), ⊤)) →+* Ab :=
    e.symm.toRingHom.comp (φ.codRestrict _ hall)
  have hρ : ∀ x, algebraMap Ab K' (ρ x) = ι x.1 := by
    intro x
    have := e.apply_symm_apply (φ.codRestrict _ hall x)
    exact congrArg Subtype.val this
  let Sρ : Spec (CommRingCat.of Ab) ⟶ Spec (CommRingCat.of
      (Algebra.adjoin ℤ (F : Set Γ(Spec (CommRingCat.of K'), ⊤)))) :=
    Spec.map (CommRingCat.ofHom ρ)
  let Sh : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of Ab) :=
    Spec.map (CommRingCat.ofHom (algebraMap Ab K'))
  have hcomp : Sh ≫ Sρ = Spec.map (CommRingCat.ofHom
      (Algebra.adjoin ℤ (F : Set Γ(Spec (CommRingCat.of K'), ⊤))).val.toRingHom ≫
        (Scheme.ΓSpecIso (CommRingCat.of K')).hom) := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact hρ x
  have P1 := IsPullback.of_hasPullback fi Sρ
  have P2 := IsPullback.of_hasPullback (pullback.snd fi Sρ) Sh
  have P : IsPullback _ _ fi (Spec.map (CommRingCat.ofHom
      (Algebra.adjoin ℤ (F : Set Γ(Spec (CommRingCat.of K'), ⊤))).val.toRingHom ≫
        (Scheme.ΓSpecIso (CommRingCat.of K')).hom)) := hcomp ▸ P2.paste_horiz P1
  refine ⟨pullback fi Sρ, pullback.snd fi Sρ,
    IsPullback.isoIsPullback _ _ P hpb, ?_, ?_⟩
  · exact IsProjectiveMorphism.baseChange hproj' Sρ
  · exact IsPullback.isoIsPullback_hom_snd _ _ P hpb

/-- **Shrinking.**  Over a domain `A` with fraction field `K'`, a projective model `T` of the smooth
projective geometrically irreducible curve `C/K'` becomes smooth of relative dimension `1` with
geometrically connected fibres after inverting some `t ≠ 0` (openness of the smooth locus,
`exists_open_smoothOfRelativeDimension_of_fiber_generic`; Stein factorization / Stacks 0E0L for
connectedness of fibres).

The base `A` is assumed Nagata (e.g. essentially of finite type over a field), so that the normal
locus of `Spec A` contains a nonempty open (Stein factorisation needs a normal base); the proof is in
`E123SpreadShrink`. -/
theorem exists_away_smooth_geomConnected (K' : Type u) [Field K']
    (A : Type u) [CommRing A] [IsDomain A] [IsNagataRing A] [Algebra A K'] [IsFractionRing A K']
    (C : Scheme.{u}) (f : C ⟶ Spec (.of K')) [IsCurve K' f] [IsProper f] [Smooth f]
    [GeometricallyIrreducible f] [IsProjectiveVariety K' f]
    (T : Scheme.{u}) (π : T ⟶ Spec (CommRingCat.of A)) (hπ : IsProjectiveMorphism π)
    (e : pullback π (Spec.map (CommRingCat.ofHom (algebraMap A K'))) ≅ C)
    (he : e.hom ≫ f = pullback.snd _ _) :
    ∃ (t : A) (_ : t ≠ 0),
      SmoothOfRelativeDimension 1
        (pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t))))) ∧
      GeomConnectedFibres
        (pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t))))) := by
  haveI : IsProper π := isProper_of_isProjectiveMorphism π hπ
  haveI : SmoothOfRelativeDimension 1 f :=
    smoothOfRelativeDimension_of_equidimensional K' f
      (TopologicalSpace.Equidimensional.of_preirreducibleSpace C) 1
      (by simpa using IsCurve.topologicalKrullDim_eq_one (k := K') (f := f))
  haveI : GeometricallyConnected f := GeometricallyIrreducible.geometricallyConnected f
  exact exists_away_smoothRel_geomConnected A K' 1 C f T π e he

/-- **G1a (spreading the curve, without the point).**  Spread (`exists_projective_spread`), shrink
(`exists_away_smooth_geomConnected`) and transport to every localization at `s * a`. -/
theorem exists_spread_model (Fb K' : Type u) [Field Fb] [Field K'] [Algebra Fb K']
    (Ab0 : Type u) [CommRing Ab0] [IsDomain Ab0] [Algebra Fb Ab0] [Algebra.FiniteType Fb Ab0]
    [Algebra Ab0 K'] [IsScalarTower Fb Ab0 K'] [IsFractionRing Ab0 K']
    (C : Scheme.{u}) (f : C ⟶ Spec (.of K')) [IsCurve K' f] [IsProper f] [Smooth f]
    [GeometricallyIrreducible f] [IsProjectiveVariety K' f] :
    ∃ (s : Ab0) (_ : s ≠ 0), ∀ (Ab : Type u) [CommRing Ab] [Algebra Ab0 Ab]
      [IsLocalization.Away s Ab] [Algebra Ab K'] [IsScalarTower Ab0 Ab K'],
      HasSpreadModel K' Ab0 C f Ab := by
  classical
  obtain ⟨s₀, hs₀, hA⟩ := exists_projective_spread K' Ab0 C f
  have hu0 : IsUnit (algebraMap Ab0 K' s₀) :=
    (map_ne_zero_iff _ (IsFractionRing.injective Ab0 K')).2 hs₀ |>.isUnit
  letI : Algebra (Localization.Away s₀) K' := (IsLocalization.Away.lift s₀ hu0).toAlgebra
  haveI : IsScalarTower Ab0 (Localization.Away s₀) K' :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq _ x).symm
  haveI : IsDomain (Localization.Away s₀) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hs₀)
  haveI : IsFractionRing (Localization.Away s₀) K' :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers s₀) _ K'
  obtain ⟨T₁, π₁, e₁, hproj, he₁⟩ := hA (Localization.Away s₀)
  haveI : IsNagataRing Ab0 := IsNagataRing.of_finiteType (IsNagataRing.of_field (K := Fb))
  haveI : IsNagataRing (Localization.Away s₀) :=
    isNagata_of_isLocalization Ab0 (Submonoid.powers s₀) _ inferInstance
  obtain ⟨t, ht, hsm, hgc⟩ :=
    exists_away_smooth_geomConnected K' (Localization.Away s₀) C f T₁ π₁ hproj e₁ he₁
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hac⟩ := IsLocalization.surj (Submonoid.powers s₀) t
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hac
    exact ht ((mul_eq_zero.1 hac).resolve_right
      (IsUnit.ne_zero (IsLocalization.map_units (Localization.Away s₀)
        (⟨s₀ ^ k, k, rfl⟩ : Submonoid.powers s₀))))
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
  -- `t` becomes a unit in `Ab`
  have htU : IsUnit (algebraMap (Localization.Away s₀) Ab t) := by
    have h1 := congrArg (algebraMap (Localization.Away s₀) Ab) hac
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h1
    refine isUnit_of_mul_isUnit_left (y := algebraMap Ab0 Ab (s₀ ^ k)) ?_
    rw [h1]
    exact haU
  let R1 := Localization.Away s₀
  let gt : Spec (.of (Localization.Away t)) ⟶ Spec (.of R1) :=
    Spec.map (CommRingCat.ofHom (algebraMap R1 (Localization.Away t)))
  let ψ : Localization.Away t →+* Ab := IsLocalization.Away.lift t htU
  have hψ : ψ.comp (algebraMap R1 (Localization.Away t)) = algebraMap R1 Ab :=
    IsLocalization.lift_comp _
  let Sψ : Spec (.of Ab) ⟶ Spec (.of (Localization.Away t)) := Spec.map (CommRingCat.ofHom ψ)
  let Sh : Spec (.of K') ⟶ Spec (.of Ab) := Spec.map (CommRingCat.ofHom (algebraMap Ab K'))
  have hcomp : Sh ≫ Sψ ≫ gt = Spec.map (CommRingCat.ofHom (algebraMap R1 K')) := by
    show Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    show algebraMap Ab K' (ψ (algebraMap R1 (Localization.Away t) x)) = _
    rw [← RingHom.comp_apply ψ, hψ, ← IsScalarTower.algebraMap_apply]
    rfl
  let Tt := pullback π₁ gt
  let πt : Tt ⟶ Spec (.of (Localization.Away t)) := pullback.snd π₁ gt
  let T := pullback πt Sψ
  have P1 := IsPullback.of_hasPullback π₁ gt
  have P2 := IsPullback.of_hasPullback πt Sψ
  have P3 := IsPullback.of_hasPullback (pullback.snd πt Sψ) Sh
  have P23 := P3.paste_horiz P2
  have P := P23.paste_horiz P1
  have hcomp' : (Sh ≫ Sψ) ≫ gt = Spec.map (CommRingCat.ofHom (algebraMap R1 K')) := by
    rw [Category.assoc]; exact hcomp
  rw [hcomp'] at P
  refine ⟨T, pullback.snd πt Sψ, P.isoPullback ≪≫ e₁, ?_, ?_, ?_, ?_⟩
  · exact (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback P2 hsm
  · exact IsProjectiveMorphism.baseChange (IsProjectiveMorphism.baseChange hproj gt) Sψ
  · exact geomConnectedFibres_pullback_snd hgc Sψ
  · simp only [Iso.trans_hom, Category.assoc]
    rw [he₁]
    exact P.isoPullback_hom_snd

end KLOS.Descent.E123

end
