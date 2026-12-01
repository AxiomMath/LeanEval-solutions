module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_Fam2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJAway

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: `modelAJ_of_poincare`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.L6

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts restrictPts' specAlg)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

theorem modelAJ_of_poincare_impl_explicit [CharZero k] (h : GSetting k Cb U T cb j π) {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
    {c' : Chart (j ≫ cb) Ab'}
    {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (P : PoincareData c' π 𝒥)
    (s : Ab') (hs : s ≠ 0)
    (H3 : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
      β (algebraMap (Ab') P.cov.B s) ≠ 0 →
      EssFT (β.comp (algebraMap (Ab') P.cov.B)) → GoodAt c' π 𝒥 P.PB β)
    (s' : Ab') (hs' : s' ≠ 0)
    (H4 : ∀ {L : Type u} [Field L] (β β' : P.cov.B →+* L) (ψ : Ab' →+* L)
        (hβ : β.comp (algebraMap (Ab') P.cov.B) = ψ)
        (hβ' : β'.comp (algebraMap (Ab') P.cov.B) = ψ),
        β (algebraMap (Ab') P.cov.B s') ≠ 0 →
        β' (algebraMap (Ab') P.cov.B s') ≠ 0 →
        ∀ b : PtsAt 𝒥 ψ, clsFor c' π 𝒥 P.PB β ψ hβ b = clsFor c' π 𝒥 P.PB β' ψ hβ' b) :
    ∃ (Ab'' : Type u) (_ : CommRing Ab'') (_ : Algebra k Ab'') (_ : IsGBase k Ab'')
      (_ : Algebra Ab' Ab'') (_ : Function.Injective (algebraMap Ab' Ab''))
      (c'' : Chart (j ≫ cb) Ab'')
      (_ : c''.ι = Spec.map (CommRingCat.ofHom (algebraMap Ab' Ab'')) ≫ c'.ι),
      Nonempty (ModelAJ c'' π (restrictGrpObj Ab'' 𝒥)) := by
  have ha : P.cov.a * s * s' ≠ 0 := mul_ne_zero (mul_ne_zero P.cov.ha hs) hs'
  haveI : IsGBase k (Localization.Away (P.cov.a * s * s')) := isGBase_away _ ha
  let c'' : Chart (j ≫ cb) (Localization.Away (P.cov.a * s * s')) := Chart.restrict c' _
  have hι : c''.ι = Spec.map (CommRingCat.ofHom (algebraMap (Ab')
    (Localization.Away (P.cov.a * s * s')))) ≫ c'.ι := rfl
  have hinj : Function.Injective (algebraMap Ab' (Localization.Away (P.cov.a * s * s'))) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  refine ⟨Localization.Away (P.cov.a * s * s'), inferInstance, inferInstance, inferInstance,
    inferInstance, hinj, c'', hι, ⟨?_⟩⟩
  exact
    { aj := fun {L} _ ψ hψ => ajR h P s s' H3 H4 c'' hι ψ hψ
      aj_injective := fun {L} _ ψ hψ => ajR_injective h P s s' H3 H4 c'' hι ψ hψ
      aj_surjective := fun {L} _ ψ hψ hpt => ajR_surjective h P s s' H3 H4 c'' hι ψ hψ hpt
      aj_spec := fun x hall s0 hs0 {L} _ ψ hψ =>
        ajR_spec h P s s' H3 H4 c'' hι ha x hall s0 hs0 ψ hψ
      aj_natural := fun {L L'} _ _ ψ hψ ρ ψ' hψ' hρ x x' hx =>
        ajR_natural h P s s' H3 H4 c'' hι ψ hψ ρ ψ' hψ' hρ x x' hx
      aj_fam := fun {S} _ _ _ φ hφe x hx σ =>
        ajR_fam h P s s' H3 H4 c'' hι ha φ hφe x hx σ }

theorem modelAJ_of_poincare_impl [CharZero k] (h : GSetting k Cb U T cb j π) {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
    {c' : Chart (j ≫ cb) Ab'}
    {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (P : PoincareData c' π 𝒥)
    (s : Ab') (hs : s ≠ 0)
    (H3 : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
      β (algebraMap (Ab') P.cov.B s) ≠ 0 →
      EssFT (β.comp (algebraMap (Ab') P.cov.B)) → GoodAt c' π 𝒥 P.PB β)
    (s' : Ab') (hs' : s' ≠ 0)
    (H4 : ∀ {L : Type u} [Field L] (β β' : P.cov.B →+* L) (ψ : Ab' →+* L)
        (hβ : β.comp (algebraMap (Ab') P.cov.B) = ψ)
        (hβ' : β'.comp (algebraMap (Ab') P.cov.B) = ψ),
        β (algebraMap (Ab') P.cov.B s') ≠ 0 →
        β' (algebraMap (Ab') P.cov.B s') ≠ 0 →
        ∀ b : PtsAt 𝒥 ψ, clsFor c' π 𝒥 P.PB β ψ hβ b = clsFor c' π 𝒥 P.PB β' ψ hβ' b) :
    ∃ (Ab'' : Type u) (_ : CommRing Ab'') (_ : Algebra k Ab'') (_ : IsGBase k Ab'')
      (c'' : Chart (j ≫ cb) Ab'')
      (J : Over (Spec (CommRingCat.of (Ab'')))) (_ : GrpObj J)
      (_ : IsCommMonObj J) (_ : IsAbelianScheme J),
      Nonempty (ModelAJ c'' π J) := by
  obtain ⟨Ab'', _, _, _, _, _, c'', _, ⟨M⟩⟩ :=
    modelAJ_of_poincare_impl_explicit h P s hs H3 s' hs' H4
  exact ⟨Ab'', inferInstance, inferInstance, inferInstance, c'', restrictGrpObj Ab'' 𝒥,
    inferInstance, KLOS.Neron.Spec.R2.L6.Ab.pullback_isCommMonObj (specAlg _ _) 𝒥,
    KLOS.Neron.Spec.R2.L6.Ab.isAbelianScheme_pullback (specAlg _ _) 𝒥, ⟨M⟩⟩

section Compat

variable [CharZero k] (h : GSetting k Cb U T cb j π) {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
  {c' : Chart (j ≫ cb) Ab'} {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥]
  (P : PoincareData c' π 𝒥) (s s' : Ab')
  (H3 : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
      β (algebraMap (Ab') P.cov.B s) ≠ 0 →
      EssFT (β.comp (algebraMap (Ab') P.cov.B)) → GoodAt c' π 𝒥 P.PB β)
  (H4 : ∀ {L : Type u} [Field L] (β β' : P.cov.B →+* L) (ψ : Ab' →+* L)
      (hβ : β.comp (algebraMap (Ab') P.cov.B) = ψ)
      (hβ' : β'.comp (algebraMap (Ab') P.cov.B) = ψ),
      β (algebraMap (Ab') P.cov.B s') ≠ 0 →
      β' (algebraMap (Ab') P.cov.B s') ≠ 0 →
      ∀ b : PtsAt 𝒥 ψ, clsFor c' π 𝒥 P.PB β ψ hβ b = clsFor c' π 𝒥 P.PB β' ψ hβ' b)
  {A'' : Type u} [CommRing A''] [Algebra (Ab') A''] [IsLocalization.Away (P.cov.a * s * s') A'']

/-- `ajA` inverts the classifying map of the Poincaré bundle at a field point `β` of the cover. -/
theorem ajA_cls_inv {L : Type u} [Field L] (ψ : A'' →+* L) (hψ : EssFT ψ)
    (β : P.cov.B →+* L)
    (hβ : β.comp (algebraMap (Ab') P.cov.B) = ψ.comp (algebraMap (Ab') A''))
    (y : PtsAt 𝒥 (ψ.comp (algebraMap (Ab') A'')))
    (hmem : clsFor c' π 𝒥 P.PB β _ hβ y ∈
      picDegZero (baseFibreπ c' π (ψ.comp (algebraMap (Ab') A'')))) :
    ajA h P s s' H3 H4 ψ hψ (Multiplicative.ofAdd ⟨clsFor c' π 𝒥 P.PB β _ hβ y, hmem⟩) = y := by
  have hs := (nz3 P s s' ψ).2.1
  have hs' := (nz3 P s s' ψ).2.2
  have hess : EssFT ((RingHom.id L).comp (ψ.comp (algebraMap (Ab') A''))) :=
    essFT_comp _ ψ (essFT_alg_away P s s') hψ
  have hγ : β.comp (algebraMap (Ab') P.cov.B) =
      (RingHom.id L).comp (ψ.comp (algebraMap (Ab') A'')) := hβ
  have h1 := ajCore_char h P s s' H3 H4 _ (gdOf P s s' ψ) hs hs'
    (essFT_comp _ ψ (essFT_alg_away P s s') hψ) β (RingHom.id L) hγ hess
    (Multiplicative.ofAdd ⟨clsFor c' π 𝒥 P.PB β _ hβ y, hmem⟩)
  rw [PtsAt.map_id] at h1
  refine h1.trans ?_
  symm
  refine eq_bTri_of_clsFor h P s H3 _ hs β (RingHom.id L) hγ hess _ y ?_
  have e : baseFibreMap c' π (RingHom.id L) (RingHom.id_comp _) =
      𝟙 (baseFibre c' π (ψ.comp (algebraMap (Ab') A''))) := by
    apply pullback.hom_ext
    · change baseFibreMap c' π (RingHom.id L) (RingHom.id_comp _) ≫ baseFibreι c' π _ =
        𝟙 _ ≫ baseFibreι c' π _
      rw [baseFibreMap_ι, Category.id_comp]
    · change baseFibreMap c' π (RingHom.id L) (RingHom.id_comp _) ≫ baseFibreπ c' π _ =
        𝟙 _ ≫ baseFibreπ c' π _
      rw [baseFibreMap_π, Category.id_comp]; simp
  rw [e]; erw [pullbackPicardHom_id]; rfl

end Compat

end KLOS.Neron.Spec.G.R2.L6

end
