module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Fam0
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Spec
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Ext

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: families version of the specialization compatibility (at the level of `𝒥/A'`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.L6

section Fam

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


section FamA

variable [CharZero k]

theorem hu_of_away (S : Type u) [CommRing S] (φ : A'' →+* S) :
    IsUnit (φ (algebraMap (Localization.Away f') A'' P.cov.a)) := by
  have h0 := (IsLocalization.Away.algebraMap_isUnit (S := A'') (P.cov.a * s * s')).map φ
  rw [map_mul, map_mul, map_mul, map_mul] at h0
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h0)

/-- Step 1 of `ajA_fam`: the generic hypothesis of `cls_eq_of_generic_family`. -/
theorem ajA_fam_generic (S : Type u) [CommRing S] [IsDomain S] (φ : A'' →+* S)
    (hφe : EssFT φ) (x : (ringFibre c' π (φ.comp (algebraMap (Localization.Away f') A''))).picardGroup)
    (hx : ∀ {L : Type u} [Field L] (t : S →+* L),
      pullbackPicardHom (ringFibreMap c' π (φ.comp (algebraMap (Localization.Away f') A'')) t) x ∈
        picDegZero (baseFibreπ c' π (t.comp (φ.comp (algebraMap (Localization.Away f') A'')))))
    (σ : PtsAt 𝒥 (φ.comp (algebraMap (Localization.Away f') A'')))
    (hgenS : PtsAt.map 𝒥 (algebraMap S (FractionRing S)) rfl σ =
      ajA h P s s' H3 H4 ((algebraMap S (FractionRing S)).comp φ)
        (essFT_comp φ _ hφe (essFT_algebraMap_fractionRing S))
        (Multiplicative.ofAdd ⟨_, hx (algebraMap S (FractionRing S))⟩))
    {M : Type u} [Field M] (γ : P.cov.B →+* M) (δ : S →+* M)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) =
      δ.comp (φ.comp (algebraMap (Localization.Away f') A'')))
    (hinj : Function.Injective δ) (hδ : EssFT δ) :
    clsFor c' π 𝒥 P.PB γ (δ.comp (φ.comp (algebraMap (Localization.Away f') A''))) hγ
        (PtsAt.map 𝒥 δ rfl σ) =
      pullbackPicardHom (ringFibreMap c' π (φ.comp (algebraMap (Localization.Away f') A'')) δ) x := by
  obtain ⟨lam, rfl⟩ : ∃ lam : FractionRing S →+* M, lam.comp (algebraMap S (FractionRing S)) = δ :=
    ⟨IsFractionRing.lift hinj, RingHom.ext fun a => IsFractionRing.lift_algebraMap hinj a⟩
  have hessψS : EssFT (φ.comp (algebraMap (Localization.Away f') A'')) :=
    essFT_comp _ φ (essFT_alg_away P s s') hφe
  have hessF : EssFT ((algebraMap S (FractionRing S)).comp φ) := essFT_comp φ (algebraMap S (FractionRing S)) hφe (essFT_algebraMap_fractionRing S)
  have hessFt : EssFT (((algebraMap S (FractionRing S)).comp φ).comp (algebraMap (Localization.Away f') A'')) :=
    essFT_comp _ ((algebraMap S (FractionRing S)).comp φ) (essFT_alg_away P s s') hessF
  have hessM : EssFT (lam.comp (((algebraMap S (FractionRing S)).comp φ).comp (algebraMap (Localization.Away f') A''))) :=
    essFT_comp _ (lam.comp (algebraMap S (FractionRing S))) hessψS hδ
  have hγ' : γ.comp (algebraMap (Localization.Away f') P.cov.B) =
      lam.comp (((algebraMap S (FractionRing S)).comp φ).comp (algebraMap (Localization.Away f') A'')) := hγ
  have hn := nz3 P s s' ((algebraMap S (FractionRing S)).comp φ)
  have c1 := ajCore_char h P s s' H3 H4 (((algebraMap S (FractionRing S)).comp φ).comp (algebraMap (Localization.Away f') A''))
    (gdOf P s s' ((algebraMap S (FractionRing S)).comp φ)) hn.2.1 hn.2.2 hessFt γ lam hγ' hessM
    (Multiplicative.ofAdd ⟨_, hx (algebraMap S (FractionRing S))⟩)
  have hpt : PtsAt.map 𝒥 (lam.comp (algebraMap S (FractionRing S))) rfl σ =
      PtsAt.map 𝒥 lam rfl (PtsAt.map 𝒥 (algebraMap S (FractionRing S)) rfl σ) := by
    rw [PtsAt.map_map]
  have hpt2 : PtsAt.map 𝒥 (lam.comp (algebraMap S (FractionRing S))) rfl σ =
      bTri h P s H3 (((algebraMap S (FractionRing S)).comp φ).comp (algebraMap (Localization.Away f') A'')) hn.2.1 γ lam hγ' hessM
        (Multiplicative.ofAdd ⟨_, hx (algebraMap S (FractionRing S))⟩) := by
    exact hpt.trans ((congrArg (PtsAt.map 𝒥 lam rfl) hgenS).trans c1)
  refine (congrArg (clsFor c' π 𝒥 P.PB γ _ hγ') hpt2).trans
    ((clsFor_bTri h P s H3 _ hn.2.1 γ lam hγ' hessM _).trans ?_)
  show pullbackPicardHom (baseFibreMap c' π lam rfl) (pullbackPicardHom _ x) = _
  rw [← pullbackPicardHom_comp_apply]
  rw [ringFibreMap_comp c' π (φ.comp (algebraMap (Localization.Away f') A'')) (algebraMap S (FractionRing S)) lam]

theorem ajA_fam (S : Type u) [CommRing S] [IsDomain S] [IsRegularRing S] (φ : A'' →+* S)
    (hφe : EssFT φ) (x : (ringFibre c' π (φ.comp (algebraMap (Localization.Away f') A''))).picardGroup)
    (hx : ∀ {L : Type u} [Field L] (t : S →+* L),
      pullbackPicardHom (ringFibreMap c' π (φ.comp (algebraMap (Localization.Away f') A'')) t) x ∈
        picDegZero (baseFibreπ c' π (t.comp (φ.comp (algebraMap (Localization.Away f') A'')))))
    (σ : PtsAt 𝒥 (φ.comp (algebraMap (Localization.Away f') A'')))
    (hgenS : PtsAt.map 𝒥 (algebraMap S (FractionRing S)) rfl σ =
      ajA h P s s' H3 H4 ((algebraMap S (FractionRing S)).comp φ)
        (essFT_comp φ _ hφe (essFT_algebraMap_fractionRing S))
        (Multiplicative.ofAdd ⟨_, hx (algebraMap S (FractionRing S))⟩))
    {L : Type u} [Field L] (t : S →+* L) (hs : EssFT t) :
    PtsAt.map 𝒥 t rfl σ = ajA h P s s' H3 H4 (t.comp φ) (essFT_comp φ t hφe hs)
      (Multiplicative.ofAdd ⟨_, hx t⟩) := by
  have hess : EssFT (t.comp φ) := essFT_comp φ t hφe hs
  have hn := nz3 P s s' (t.comp φ)
  have hessψ : EssFT ((t.comp φ).comp (algebraMap (Localization.Away f') A'')) :=
    essFT_comp _ (t.comp φ) (essFT_alg_away P s s') hess
  obtain ⟨gd, hgd⟩ : ∃ gd : GalData P ((t.comp φ).comp (algebraMap (Localization.Away f') A'')),
      gd = gdOf P s s' (t.comp φ) := ⟨_, rfl⟩
  suffices H : PtsAt.map 𝒥 t rfl σ = ajCore h P s s' H3 H4 (t.comp φ |>.comp (algebraMap (Localization.Away f') A'')) gd
      hn.2.1 hn.2.2 hessψ (Multiplicative.ofAdd ⟨_, hx t⟩) by
    rw [hgd] at H; exact H
  have hu : IsUnit ((φ.comp (algebraMap (Localization.Away f') A'')) P.cov.a) :=
    hu_of_away P s s' S φ
  have hext := cls_eq_of_generic_family h P (φ.comp (algebraMap (Localization.Away f') A'')) hu x σ
    (fun {M} _ γ δ hγ hinj hδ => ajA_fam_generic h P s s' H3 H4 S φ hφe x hx σ hgenS γ δ hγ hinj hδ)
    gd.β ((algebraMap L gd.L'').comp t) gd.hβ (essFT_comp t _ hs essFT_algebraMap_of_finite)
  have hrw := ajCore_char h P s s' H3 H4 _ gd hn.2.1 hn.2.2 hessψ gd.β (algebraMap L gd.L'') gd.hβ
    (essFT_comp _ _ hessψ essFT_algebraMap_of_finite) (Multiplicative.ofAdd ⟨_, hx t⟩)
  apply ptsMap_injective 𝒥 (algebraMap L gd.L'') rfl
  have hmm : PtsAt.map 𝒥 (algebraMap L gd.L'') rfl (PtsAt.map 𝒥 t rfl σ) =
      PtsAt.map 𝒥 ((algebraMap L gd.L'').comp t) rfl σ := by
    rw [PtsAt.map_map]
  refine hmm.trans ((eq_bTri_of_clsFor h P s H3 _ hn.2.1 gd.β (algebraMap L gd.L'') gd.hβ
    (essFT_comp _ _ hessψ essFT_algebraMap_of_finite) (Multiplicative.ofAdd ⟨_, hx t⟩) _ ?_).trans hrw.symm)
  refine hext.trans ?_
  have hc := ringFibreMap_comp c' π (φ.comp (algebraMap (Localization.Away f') A'')) t
    (algebraMap L gd.L'')
  exact ((pullbackPicardHom_comp_apply _ _ x).symm.trans (congrArg (fun f => pullbackPicardHom f x) hc)).symm

end FamA

end Fam

end KLOS.Neron.Spec.R2.L6

end
