module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Sec

set_option maxSynthPendingDepth 3

/-!
# L6: proof of `cls_eq_of_generic` (EXT-3) from the L5 core over `Spec B[1/a'']`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.L6

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- Algebraic core of the generic-point argument: a ring map `γ : B → M` inverting
`a₀ = a''` and compatible with `δ : A'' → M` over the base factors through `B[1/a₀]`,
extending `δ` along `δR`. -/
theorem exists_lift_away_comp {F A'' B M : Type u} [CommRing F] [CommRing A''] [CommRing B]
    [Field M] [Algebra F A''] [Algebra F B] (a'' : F) [IsLocalization.Away a'' A'']
    (δR : A'' →+* Localization.Away (algebraMap F B a''))
    (hδR : δR.comp (algebraMap F A'') = algebraMap F (Localization.Away (algebraMap F B a'')))
    (γ : B →+* M) (δ : A'' →+* M) (hγu : IsUnit (γ (algebraMap F B a'')))
    (hψ1 : δ.comp (algebraMap F A'') = γ.comp (algebraMap F B)) :
    ∃ ρ : Localization.Away (algebraMap F B a'') →+* M,
      ρ.comp (algebraMap B (Localization.Away (algebraMap F B a''))) = γ ∧ ρ.comp δR = δ := by
  have hρ : (IsLocalization.Away.lift (algebraMap F B a'') (g := γ) hγu).comp
      (algebraMap B (Localization.Away (algebraMap F B a''))) = γ :=
    IsLocalization.Away.lift_comp (S := Localization.Away (algebraMap F B a'')) _ hγu
  refine ⟨IsLocalization.Away.lift (algebraMap F B a'') (g := γ) hγu, hρ, ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers a'')
  rw [RingHom.comp_assoc, hδR]
  show (IsLocalization.Away.lift (algebraMap F B a'') (g := γ) hγu).comp
    ((algebraMap B (Localization.Away (algebraMap F B a''))).comp (algebraMap F B)) = _
  rw [← RingHom.comp_assoc, hρ]
  exact hψ1.symm

/-- **(EXT-3), proved.** -/
theorem cls_eq_of_generic_proof (h : KLOS.Neron.Setting k U T j π) {f' : k[X]}
    (c' : Chart (j ≫ P1.toSpec k) f')
    {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥]
    (P : PoincareData c' π 𝒥) {A'' : Type u} [CommRing A''] [Algebra (Localization.Away f') A'']
    (a'' : Localization.Away f') (ha'' : a'' ≠ 0) [IsLocalization.Away a'' A'']
    (sg : PtsAt 𝒥 (algebraMap (Localization.Away f') A'')) (x : T.picardGroup)
    (hgen : ∀ {M : Type u} [Field M] (γ : P.cov.B →+* M) (δ : A'' →+* M)
      (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) =
        δ.comp (algebraMap (Localization.Away f') A'')),
      Function.Injective δ → EssFT δ →
      clsFor c' π 𝒥 P.PB γ _ hγ (PtsAt.map 𝒥 δ rfl sg) =
        pullbackPicardHom (baseFibreι c' π (δ.comp (algebraMap (Localization.Away f') A''))) x)
    {M : Type u} [Field M] (γ : P.cov.B →+* M) (δ : A'' →+* M)
    (ψ1 : Localization.Away f' →+* M)
    (hψ1 : δ.comp (algebraMap (Localization.Away f') A'') = ψ1)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = ψ1) (hδ : EssFT δ) :
    clsFor c' π 𝒥 P.PB γ ψ1 hγ (PtsAt.map 𝒥 δ hψ1 sg) =
        pullbackPicardHom (baseFibreι c' π ψ1) x := by
  have hf' : f' ≠ 0 := by
    rintro rfl
    have hu : IsUnit (algebraMap k[X] (Localization.Away (0 : k[X])) 0) :=
      IsLocalization.Away.algebraMap_isUnit 0
    rw [map_zero, isUnit_zero_iff] at hu
    haveI := subsingleton_of_zero_eq_one hu
    exact P.cov.ha (Subsingleton.elim _ _)
  haveI := isDomain_away hf'
  -- the ring `R = B[1/a'']`
  set B := P.cov.B with hB
  set a₀ : B := algebraMap (Localization.Away f') B a'' with ha₀def
  have ha₀ : a₀ ≠ 0 := fun h0 => ha'' (P.cov.algebraMap_injective (h0.trans (map_zero _).symm))
  haveI : IsDomain (Localization.Away a₀) := Localization.Away.isDomain ha₀
  haveI : IsRegularRing B := cover_isRegularRing P.cov
  haveI : IsRegularRing (Localization.Away a₀) :=
    R2.isRegularRing_of_isLocalization B (Submonoid.powers a₀) _
  -- the map `A'' → R`
  have hunit : IsUnit (algebraMap (Localization.Away f') (Localization.Away a₀) a'') :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a₀) a₀
  let δR : A'' →+* Localization.Away a₀ :=
    IsLocalization.Away.lift a'' (g := algebraMap (Localization.Away f') (Localization.Away a₀)) hunit
  have hδR : δR.comp (algebraMap (Localization.Away f') A'') =
      algebraMap (Localization.Away f') (Localization.Away a₀) :=
    IsLocalization.Away.lift_comp (S := A'') a'' hunit
  let sR : PtsAt 𝒥 (algebraMap (Localization.Away f') (Localization.Away a₀)) :=
    PtsAt.map 𝒥 δR hδR sg
  let N := NLoc c' π 𝒥 a₀ P.PB x sR
  have hNρ := fun {M' : Type u} [Field M'] (ρ : Localization.Away a₀ →+* M') =>
    NLoc_restrict c' π 𝒥 a₀ P.PB x sR ρ
  -- the generic point of `Spec R`
  have hRinj : Function.Injective (algebraMap (Localization.Away f') (Localization.Away a₀)) := by
    rw [IsScalarTower.algebraMap_eq (Localization.Away f') B (Localization.Away a₀)]
    exact (IsLocalization.injective (Localization.Away a₀)
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha₀)).comp P.cov.algebraMap_injective
  have hδRinj : Function.Injective δR := by
    refine (IsLocalization.lift_injective_iff (M := Submonoid.powers a'') (S := A'') _).2 ?_
    intro x y
    constructor
    · intro hxy
      have := congrArg δR hxy
      rwa [← RingHom.comp_apply, ← RingHom.comp_apply, hδR] at this
    · intro hxy
      rw [hRinj hxy]
  -- finite type of `R` over `A''`
  haveI : Module.Flat (Localization.Away f') (Localization.Away P.cov.a) :=
    IsLocalization.flat _ (Submonoid.powers P.cov.a)
  haveI : Algebra.FiniteType (Localization.Away f') B :=
    Algebra.FiniteType.trans (S := Localization.Away P.cov.a) inferInstance inferInstance
  haveI : Algebra.FiniteType (Localization.Away f') (Localization.Away a₀) :=
    Algebra.FiniteType.trans (S := B) inferInstance (instFiniteTypeAway a₀)
  have hessδR : EssFT δR := by
    letI : Algebra A'' (Localization.Away a₀) := δR.toAlgebra
    haveI : IsScalarTower (Localization.Away f') A'' (Localization.Away a₀) :=
      IsScalarTower.of_algebraMap_eq (fun y => by
        have := congrArg (fun m => m y) hδR
        exact this.symm)
    haveI : Algebra.FiniteType A'' (Localization.Away a₀) :=
      Algebra.FiniteType.of_restrictScalars_finiteType (Localization.Away f') A'' _
    exact Algebra.EssFiniteType.of_finiteType A'' _
  let ρ₀ := algebraMap (Localization.Away a₀) (FractionRing (Localization.Away a₀))
  have hgen' : ∀ {M' : Type u} [Field M'] (γ' : B →+* M') (δ' : A'' →+* M')
      (ψ' : Localization.Away f' →+* M')
      (hψ' : δ'.comp (algebraMap (Localization.Away f') A'') = ψ')
      (hγ' : γ'.comp (algebraMap (Localization.Away f') B) = ψ'),
      Function.Injective δ' → EssFT δ' →
      clsFor c' π 𝒥 P.PB γ' ψ' hγ' (PtsAt.map 𝒥 δ' hψ' sg) =
        pullbackPicardHom (baseFibreι c' π ψ') x := by
    intro M' _ γ' δ' ψ' hψ' hγ' hi he
    subst hψ'
    exact hgen γ' δ' hγ' hi he
  have h0 : pullbackPicardHom (clsAux c' π ρ₀) N = 0 := by
    rw [hNρ ρ₀, sub_eq_zero]
    have hψ₀ : (ρ₀.comp δR).comp (algebraMap (Localization.Away f') A'') =
        (ρ₀.comp (algebraMap B (Localization.Away a₀))).comp (algebraMap (Localization.Away f') B) := by
      rw [RingHom.comp_assoc, hδR]; rfl
    have := hgen' (ρ₀.comp (algebraMap B (Localization.Away a₀))) (ρ₀.comp δR)
      ((ρ₀.comp (algebraMap B (Localization.Away a₀))).comp (algebraMap (Localization.Away f') B))
      hψ₀ rfl ((IsFractionRing.injective _ _).comp hδRinj) (essFT_comp _ _ hessδR
        (essFT_algebraMap_fractionRing _))
    have e : PtsAt.map 𝒥 ρ₀ (by rfl) sR = PtsAt.map 𝒥 (ρ₀.comp δR) hψ₀ sg :=
      PtsAt.map_map 𝒥 δR ρ₀ hδR _ sg
    exact (congrArg (fun z => cls c' π 𝒥 P.PB _ z) e).trans this
  have hall : ∀ {M' : Type u} [Field M'] (ρ : Localization.Away a₀ →+* M'),
      pullbackPicardHom (clsAux c' π ρ) N = 0 := fun {M'} _ ρ =>
    fibre_trivial_of_generic_ring h c' (Localization.Away a₀) N h0 ρ
  -- the field point of `R` determined by `(γ, δ)`
  subst hγ
  have hγu : IsUnit (γ a₀) := by
    have : γ a₀ = δ (algebraMap (Localization.Away f') A'' a'') := by
      have := congrArg (fun m => m a'') hψ1
      exact this.symm
    rw [this]
    exact (IsLocalization.Away.algebraMap_isUnit (S := A'') a'').map δ
  obtain ⟨ρ, hρ, hρδ⟩ := exists_lift_away_comp a'' δR hδR γ δ hγu hψ1
  subst hρ
  subst hρδ
  have h1 := hall ρ
  rw [hNρ ρ, sub_eq_zero] at h1
  have e : PtsAt.map 𝒥 ρ (by rfl) sR = PtsAt.map 𝒥 (ρ.comp δR) hψ1 sg :=
    PtsAt.map_map 𝒥 δR ρ hδR _ sg
  rw [e] at h1
  exact h1

end KLOS.Neron.Spec.R2.L6

end
