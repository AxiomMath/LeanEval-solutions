module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Core

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: the Abel–Jacobi package over `A'' = A'_{a'}` and its specialization compatibility
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.L6

section Spec

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  (h : KLOS.Neron.Setting k U T j π) {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
  {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥]
  (P : PoincareData c' π 𝒥)
  (s s' : Localization.Away f')
  (H3 : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
      β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
      EssFT (β.comp (algebraMap (Localization.Away f') P.cov.B)) → GoodAt c' π 𝒥 P.PB β)
  (H4 : ∀ {L : Type u} [Field L] (β β' : P.cov.B →+* L) (ψ : Localization.Away f' →+* L)
      (hβ : β.comp (algebraMap (Localization.Away f') P.cov.B) = ψ)
      (hβ' : β'.comp (algebraMap (Localization.Away f') P.cov.B) = ψ),
      β (algebraMap (Localization.Away f') P.cov.B s') ≠ 0 →
      β' (algebraMap (Localization.Away f') P.cov.B s') ≠ 0 →
      ∀ b : PtsAt 𝒥 ψ, clsFor c' π 𝒥 P.PB β ψ hβ b = clsFor c' π 𝒥 P.PB β' ψ hβ' b)
  {A'' : Type u} [CommRing A''] [Algebra (Localization.Away f') A'']
  [IsLocalization.Away (P.cov.a * s * s') A'']

include P s s'

theorem essFT_alg_away : EssFT (algebraMap (Localization.Away f') A'') :=
  essFT_algebraMap_localization (Submonoid.powers (P.cov.a * s * s'))

variable {L : Type u} [Field L]

theorem nz3 (ψ : A'' →+* L) :
    ψ.comp (algebraMap (Localization.Away f') A'') P.cov.a ≠ 0 ∧
    ψ.comp (algebraMap (Localization.Away f') A'') s ≠ 0 ∧
    ψ.comp (algebraMap (Localization.Away f') A'') s' ≠ 0 := by
  have := ne_zero_of_inv (P.cov.a * s * s') ψ (IsLocalization.Away.algebraMap_isUnit _)
    
  rw [map_mul, map_mul] at this
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul this), right_ne_zero_of_mul (left_ne_zero_of_mul this),
    right_ne_zero_of_mul this⟩

/-- Galois data for each field point of `A''`. -/
def gdOf [CharZero k] (ψ : A'' →+* L) :
    GalData P (ψ.comp (algebraMap (Localization.Away f') A'')) :=
  Classical.choice (exists_galData P _ (nz3 P s s' ψ).1)

/-- The Abel–Jacobi map at a field point of `A''`. -/
def ajA [CharZero k] (ψ : A'' →+* L) (hψ : EssFT ψ) :
    Multiplicative (picDegZero (baseFibreπ c' π (ψ.comp (algebraMap (Localization.Away f') A'')))) →*
      PtsAt 𝒥 (ψ.comp (algebraMap (Localization.Away f') A'')) :=
  ajCore h P s s' H3 H4 _ (gdOf P s s' ψ) (nz3 P s s' ψ).2.1 (nz3 P s s' ψ).2.2
    (essFT_comp _ ψ (essFT_alg_away P s s') hψ)

theorem ajA_eq [CharZero k] (ψ : A'' →+* L) (hψ : EssFT ψ) :
    ajA h P s s' H3 H4 ψ hψ =
      ajCore h P s s' H3 H4 _ (gdOf P s s' ψ) (nz3 P s s' ψ).2.1 (nz3 P s s' ψ).2.2
        (essFT_comp _ ψ (essFT_alg_away P s s') hψ) := rfl

theorem ajA_injective [CharZero k] (ψ : A'' →+* L) (hψ : EssFT ψ) :
    Function.Injective (ajA h P s s' H3 H4 ψ hψ) :=
  ajCore_injective h P s s' H3 H4 _ (gdOf P s s' ψ) (nz3 P s s' ψ).2.1 (nz3 P s s' ψ).2.2 _

theorem ajA_surjective [CharZero k] (ψ : A'' →+* L) (hψ : EssFT ψ)
    (hpt : ∃ σ : Spec (CommRingCat.of L) ⟶
      baseFibre c' π (ψ.comp (algebraMap (Localization.Away f') A'')),
      σ ≫ baseFibreπ c' π (ψ.comp (algebraMap (Localization.Away f') A'')) = 𝟙 _) :
    Function.Surjective (ajA h P s s' H3 H4 ψ hψ) :=
  ajCore_surjective h P s s' H3 H4 _ (gdOf P s s' ψ) (nz3 P s s' ψ).2.1 (nz3 P s s' ψ).2.2 _ hpt

section SpecThm

variable [CharZero k] [IsDomain A'']

/-- Step 1: the generic hypothesis of `cls_eq_of_generic`, from the generic specialization. -/
theorem ajA_generic (sg : PtsAt 𝒥 (algebraMap (Localization.Away f') A'')) (x : T.picardGroup)
    (hall : ∀ {L : Type u} [Field L] (ψ : A'' →+* L),
      pullbackPicardHom (baseFibreι c' π (ψ.comp (algebraMap (Localization.Away f') A''))) x ∈
        picDegZero (baseFibreπ c' π (ψ.comp (algebraMap (Localization.Away f') A''))))
    (hs0 : PtsAt.map 𝒥 (algebraMap A'' (FractionRing A'')) rfl sg =
      ajA h P s s' H3 H4 (algebraMap A'' (FractionRing A'')) (essFT_algebraMap_fractionRing A'')
        (Multiplicative.ofAdd ⟨_, hall (algebraMap A'' (FractionRing A''))⟩))
    {M : Type u} [Field M] (γ : P.cov.B →+* M) (δ : A'' →+* M)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) =
      δ.comp (algebraMap (Localization.Away f') A''))
    (hinj : Function.Injective δ) (hδ : EssFT δ) :
    clsFor c' π 𝒥 P.PB γ _ hγ (PtsAt.map 𝒥 δ rfl sg) =
      pullbackPicardHom (baseFibreι c' π (δ.comp (algebraMap (Localization.Away f') A''))) x := by
  obtain ⟨κ0, hκ⟩ : ∃ κ0 : FractionRing A'' →+* M, κ0.comp (algebraMap A'' (FractionRing A'')) = δ :=
    ⟨IsFractionRing.lift hinj, RingHom.ext fun a => IsFractionRing.lift_algebraMap hinj a⟩
  have hγ' : γ.comp (algebraMap (Localization.Away f') P.cov.B) =
      κ0.comp ((algebraMap A'' (FractionRing A'')).comp (algebraMap (Localization.Away f') A'')) := by
    rw [hγ, ← hκ]; rfl
  have hessM : EssFT (κ0.comp ((algebraMap A'' (FractionRing A'')).comp (algebraMap (Localization.Away f') A''))) := by
    have : κ0.comp ((algebraMap A'' (FractionRing A'')).comp (algebraMap (Localization.Away f') A'')) =
        δ.comp (algebraMap (Localization.Away f') A'') := by rw [← hκ]; rfl
    rw [this]
    exact essFT_comp _ δ (essFT_alg_away P s s') hδ
  have hchar := ajCore_char h P s s' H3 H4 ((algebraMap A'' (FractionRing A'')).comp (algebraMap (Localization.Away f') A''))
    (gdOf P s s' (algebraMap A'' (FractionRing A''))) (nz3 P s s' (algebraMap A'' (FractionRing A''))).2.1
    (nz3 P s s' (algebraMap A'' (FractionRing A''))).2.2
    (essFT_comp _ _ (essFT_alg_away P s s') (essFT_algebraMap_fractionRing A'')) γ κ0 hγ' hessM
    (Multiplicative.ofAdd ⟨_, hall (algebraMap A'' (FractionRing A''))⟩)
  have hchar2 : PtsAt.map 𝒥 κ0 rfl (PtsAt.map 𝒥 (algebraMap A'' (FractionRing A'')) rfl sg) =
      bTri h P s H3 ((algebraMap A'' (FractionRing A'')).comp (algebraMap (Localization.Away f') A''))
        (nz3 P s s' (algebraMap A'' (FractionRing A''))).2.1 γ κ0 hγ' hessM
        (Multiplicative.ofAdd ⟨_, hall (algebraMap A'' (FractionRing A''))⟩) := by
    exact (congrArg (PtsAt.map 𝒥 κ0 rfl) hs0).trans hchar
  have key : ∀ (ψ1 : Localization.Away f' →+* M)
      (e : κ0.comp ((algebraMap A'' (FractionRing A'')).comp (algebraMap (Localization.Away f') A'')) = ψ1)
      (hγ1 : γ.comp (algebraMap (Localization.Away f') P.cov.B) = ψ1),
      clsFor c' π 𝒥 P.PB γ ψ1 hγ1 (PtsAt.map 𝒥 κ0 e
        (PtsAt.map 𝒥 (algebraMap A'' (FractionRing A'')) rfl sg)) =
      pullbackPicardHom (baseFibreι c' π ψ1) x := by
    intro ψ1 e hγ1
    subst e
    have hc : PtsAt.map 𝒥 κ0 rfl (PtsAt.map 𝒥 (algebraMap A'' (FractionRing A'')) rfl sg) =
        PtsAt.map 𝒥 κ0 rfl (PtsAt.map 𝒥 (algebraMap A'' (FractionRing A'')) rfl sg) := rfl
    rw [hchar2]
    rw [clsFor_bTri h P s H3 _ (nz3 P s s' (algebraMap A'' (FractionRing A''))).2.1 γ κ0 hγ' hessM]
    exact pullback_baseFibreMap_ι' c' κ0 rfl x
  have e0 : κ0.comp ((algebraMap A'' (FractionRing A'')).comp (algebraMap (Localization.Away f') A'')) =
      δ.comp (algebraMap (Localization.Away f') A'') := by rw [← hκ]; rfl
  have := key _ e0 hγ
  rw [PtsAt.map_map] at this
  rw [← this]
  congr 1
  exact PtsAt.map_congr 𝒥 (by rw [← hκ]) _ _ sg

/-- **Specialization compatibility** (`ModelAJ.aj_spec`, at the level of `A'`-points). -/
theorem ajA_spec (ha : P.cov.a * s * s' ≠ 0)
    (sg : PtsAt 𝒥 (algebraMap (Localization.Away f') A'')) (x : T.picardGroup)
    (hall : ∀ {L : Type u} [Field L] (ψ : A'' →+* L),
      pullbackPicardHom (baseFibreι c' π (ψ.comp (algebraMap (Localization.Away f') A''))) x ∈
        picDegZero (baseFibreπ c' π (ψ.comp (algebraMap (Localization.Away f') A''))))
    (hs0 : PtsAt.map 𝒥 (algebraMap A'' (FractionRing A'')) rfl sg =
      ajA h P s s' H3 H4 (algebraMap A'' (FractionRing A'')) (essFT_algebraMap_fractionRing A'')
        (Multiplicative.ofAdd ⟨_, hall (algebraMap A'' (FractionRing A''))⟩))
    {L : Type u} [Field L] (ψ : A'' →+* L) (hψ : EssFT ψ) :
    PtsAt.map 𝒥 ψ rfl sg =
      ajA h P s s' H3 H4 ψ hψ (Multiplicative.ofAdd ⟨_, hall ψ⟩) := by
  have hC := cls_eq_of_generic h c' P (P.cov.a * s * s') ha sg x
    (fun γ δ hγ hi he => ajA_generic h P s s' H3 H4 sg x hall hs0 γ δ hγ hi he)
    (gdOf P s s' ψ).β ((algebraMap L (gdOf P s s' ψ).L'').comp ψ)
    ((algebraMap L (gdOf P s s' ψ).L'').comp (ψ.comp (algebraMap (Localization.Away f') A''))) rfl
    (gdOf P s s' ψ).hβ (essFT_comp ψ _ hψ essFT_algebraMap_of_finite)
  have hess : EssFT (ψ.comp (algebraMap (Localization.Away f') A'')) :=
    essFT_comp _ ψ (essFT_alg_away P s s') hψ
  have main : ∀ x' : Multiplicative (picDegZero (baseFibreπ c' π
      (ψ.comp (algebraMap (Localization.Away f') A'')))),
      (Multiplicative.toAdd x').1 = pullbackPicardHom (baseFibreι c' π
        (ψ.comp (algebraMap (Localization.Away f') A''))) x →
      PtsAt.map 𝒥 ψ rfl sg = ajA h P s s' H3 H4 ψ hψ x' := by
    intro x' hx'
    apply ptsMap_injective 𝒥 (algebraMap L (gdOf P s s' ψ).L'') rfl
    show ptsIota P _ (gdOf P s s' ψ) _ = ptsIota P _ (gdOf P s s' ψ) _
    have hR := ptsIota_ajCore h P s s' H3 H4 _ (gdOf P s s' ψ) (nz3 P s s' ψ).2.1
      (nz3 P s s' ψ).2.2 hess x'
    refine Eq.trans ?_ hR.symm
    have hess2 : EssFT ((algebraMap L (gdOf P s s' ψ).L'').comp
        (ψ.comp (algebraMap (Localization.Away f') A''))) :=
      essFT_comp _ _ hess essFT_algebraMap_of_finite
    refine eq_bTri_of_clsFor h P s H3 _ (nz3 P s s' ψ).2.1 (gdOf P s s' ψ).β
      (algebraMap L (gdOf P s s' ψ).L'') (gdOf P s s' ψ).hβ hess2 x' _ ?_
    rw [hx']
    have hpts : ptsIota P _ (gdOf P s s' ψ) (PtsAt.map 𝒥 ψ rfl sg) =
        PtsAt.map 𝒥 ((algebraMap L (gdOf P s s' ψ).L'').comp ψ) rfl sg := by
      show PtsAt.map 𝒥 (algebraMap L (gdOf P s s' ψ).L'') rfl (PtsAt.map 𝒥 ψ rfl sg) = _
      rw [PtsAt.map_map]
    exact (congrArg (clsFor c' π 𝒥 P.PB (gdOf P s s' ψ).β _ (gdOf P s s' ψ).hβ) hpts).trans
      (hC.trans (pullback_baseFibreMap_ι' c' _ rfl x).symm)
  exact main _ rfl

end SpecThm

end Spec

end KLOS.Neron.Spec.R2.L6

end
