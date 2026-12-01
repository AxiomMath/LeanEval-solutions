module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Fam1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Nat3

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: transfer of the families statement to the restricted chart
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.L6

section Model

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts restrictPts' specAlg)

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
  {f'' : k[X]} [Algebra (Localization.Away f') (Localization.Away f'')]
  [IsLocalization.Away (P.cov.a * s * s') (Localization.Away f'')]
  (c'' : Chart (j ≫ P1.toSpec k) f'')
  (hι : c''.ι = Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f')
    (Localization.Away f''))) ≫ c'.ι)
variable [CharZero k]

/-- `T_{R}` for the restricted chart is `T_{φ ∘ g}` for the original chart (any ring `R`). -/
def ringFibreIso {R : Type u} [CommRing R] (φ : Localization.Away f'' →+* R) :
    ringFibre c'' π φ ≅ ringFibre c' π (φ.comp (algebraMap (Localization.Away f') (Localization.Away f''))) :=
  pullback.congrHom rfl (by
    rw [hι, ← Category.assoc, ← Spec.map_comp]; rfl)

theorem ringFibre_square {R L : Type u} [CommRing R] [Field L] (φ : Localization.Away f'' →+* R)
    (t : R →+* L) :
    (fibreIso π c' c'' _ hι (t.comp φ)).hom ≫
      ringFibreMap c' π (φ.comp (algebraMap (Localization.Away f') (Localization.Away f''))) t =
    ringFibreMap c'' π φ t ≫ (ringFibreIso (π := π) (c' := c') c'' hι φ).hom := by
  unfold fibreIso ringFibreIso ringFibreMap baseFibre
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]
    erw [pullback.congrHom_hom, pullback.congrHom_hom]
    simp only [pullback.map, Category.comp_id, Category.assoc]
    erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
  · simp only [Category.assoc, pullback.lift_snd]
    erw [pullback.congrHom_hom, pullback.congrHom_hom]
    simp only [pullback.map, Category.comp_id, Category.assoc]
    erw [pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd]

theorem ringFibre_square' {R L : Type u} [CommRing R] [Field L] (φ : Localization.Away f'' →+* R)
    (t : R →+* L) :
    ringFibreMap c' π (φ.comp (algebraMap (Localization.Away f') (Localization.Away f''))) t ≫
        (ringFibreIso (π := π) (c' := c') c'' hι φ).inv =
      (fibreIso π c' c'' _ hι (t.comp φ)).inv ≫ ringFibreMap c'' π φ t := by
  have sq := ringFibre_square (π := π) (c' := c') c'' hι φ t
  have := congrArg (fun z => (fibreIso π c' c'' _ hι (t.comp φ)).inv ≫ z ≫
    (ringFibreIso (π := π) (c' := c') c'' hι φ).inv) sq
  simpa using this

theorem ringFibre_pullback {R L : Type u} [CommRing R] [Field L] (φ : Localization.Away f'' →+* R)
    (t : R →+* L) (x : (ringFibre c'' π φ).picardGroup) :
    pullbackPicardHom (ringFibreMap c' π (φ.comp (algebraMap (Localization.Away f') (Localization.Away f''))) t)
      (pullbackPicardHom (ringFibreIso (π := π) (c' := c') c'' hι φ).inv x) =
    pullbackPicardHom (fibreIso π c' c'' _ hι (t.comp φ)).inv
      (pullbackPicardHom (ringFibreMap c'' π φ t) x) := by
  rw [← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply,
    ringFibre_square' (π := π) (c' := c') c'' hι φ t]

theorem mem_deg_of_iso {L : Type u} [Field L] (ψ : Localization.Away f'' →+* L)
    (z : (baseFibre c'' π ψ).picardGroup) (hz : z ∈ picDegZero (baseFibreπ c'' π ψ)) :
    pullbackPicardHom (fibreIso π c' c'' _ hι ψ).inv z ∈
      picDegZero (baseFibreπ c' π (ψ.comp (algebraMap (Localization.Away f') (Localization.Away f'')))) :=
  (mem_picDegZero_pullback_iff (fibreIso π c' c'' _ hι ψ).inv
    (baseFibreπ c'' π ψ) (baseFibreπ c' π
      (ψ.comp (algebraMap (Localization.Away f') (Localization.Away f''))))
    (by rw [← fibreIso_hom_π π c' c'' _ hι ψ, Iso.inv_hom_id_assoc]) _).2 hz

theorem ajR_fam [IsDomain (Localization.Away f'')] (ha : P.cov.a * s * s' ≠ 0)
    {S : Type u} [CommRing S] [IsDomain S] [IsRegularRing S]
    (φ : Localization.Away f'' →+* S) (hφe : EssFT φ) (x : (ringFibre c'' π φ).picardGroup)
    (hx : ∀ {L : Type u} [Field L] (t : S →+* L),
      pullbackPicardHom (ringFibreMap c'' π φ t) x ∈ picDegZero (baseFibreπ c'' π (t.comp φ)))
    (σ : PtsAt (KLOS.MordellWeil.Weak.Spreading.restrictGrpObj (Localization.Away f'') 𝒥) φ) :
    PtsAt.map _ (algebraMap S (FractionRing S)) rfl σ =
      ajR h P s s' H3 H4 c'' hι ((algebraMap S (FractionRing S)).comp φ)
        (essFT_comp φ _ hφe (essFT_algebraMap_fractionRing S))
        (Multiplicative.ofAdd ⟨_, hx (algebraMap S (FractionRing S))⟩) →
    ∀ {L : Type u} [Field L] (t : S →+* L) (hs : EssFT t),
      PtsAt.map _ t rfl σ = ajR h P s s' H3 H4 c'' hι (t.comp φ) (essFT_comp φ t hφe hs)
        (Multiplicative.ofAdd ⟨_, hx t⟩) := by
  intro hgen L _ t hs
  obtain ⟨σ', hσ'⟩ : ∃ σ' : PtsAt 𝒥 (φ.comp (algebraMap (Localization.Away f') (Localization.Away f''))),
      σ' = restrictPts' 𝒥 φ _ rfl σ := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = pullbackPicardHom (ringFibreIso (π := π) (c' := c') c'' hι φ).inv x :=
    ⟨_, rfl⟩
  have hx2 : ∀ {L : Type u} [Field L] (t : S →+* L),
      pullbackPicardHom (ringFibreMap c' π (φ.comp (algebraMap (Localization.Away f') (Localization.Away f''))) t) x' ∈
        picDegZero (baseFibreπ c' π (t.comp (φ.comp (algebraMap (Localization.Away f') (Localization.Away f''))))) := by
    intro L _ t
    subst hx'
    rw [ringFibre_pullback c'' hι φ t x]
    exact mem_deg_of_iso c'' hι (t.comp φ) _ (hx t)
  have hsymm : ∀ {L : Type u} [Field L] (t : S →+* L),
      (eqv c'' hι (t.comp φ)).symm (Multiplicative.ofAdd ⟨_, hx t⟩) =
        Multiplicative.ofAdd ⟨_, hx2 t⟩ := by
    intro L _ t
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    subst hx'
    refine (eqv_symm_val c'' hι _).trans ?_
    exact (ringFibre_pullback c'' hι φ t x).symm
  have hmapσ : ∀ {L : Type u} [Field L] (t : S →+* L),
      restrictPts 𝒥 (t.comp φ) (PtsAt.map _ t rfl σ) = PtsAt.map 𝒥 t rfl σ' := by
    intro L _ t
    subst hσ'
    exact KLOS.MordellWeil.Weak.Spreading.restrictPts'_map 𝒥 (ψ := φ) (ψ' := t.comp φ)
      (ψ₁ := φ.comp (algebraMap (Localization.Away f') (Localization.Away f'')))
      (ψ₁' := (t.comp φ).comp (algebraMap (Localization.Away f') (Localization.Away f'')))
      rfl rfl t rfl rfl σ
  have hgenS : PtsAt.map 𝒥 (algebraMap S (FractionRing S)) rfl σ' =
      ajA h P s s' H3 H4 ((algebraMap S (FractionRing S)).comp φ)
        (essFT_comp φ _ hφe (essFT_algebraMap_fractionRing S))
        (Multiplicative.ofAdd ⟨_, hx2 (algebraMap S (FractionRing S))⟩) := by
    refine (hmapσ (algebraMap S (FractionRing S))).symm.trans ?_
    refine (congrArg (restrictPts 𝒥 _) hgen).trans ?_
    refine (ajR_cancel h P s s' H3 H4 c'' hι _ (essFT_comp φ _ hφe (essFT_algebraMap_fractionRing S))
      (Multiplicative.ofAdd ⟨_, hx (algebraMap S (FractionRing S))⟩)).trans ?_
    exact congrArg (ajA h P s s' H3 H4 _ _) (hsymm (algebraMap S (FractionRing S)))
  have hfin := ajA_fam h P s s' H3 H4 S φ hφe x' hx2 σ' hgenS t hs
  apply (restrictPts 𝒥 (t.comp φ)).injective
  refine (hmapσ t).trans (hfin.trans ?_)
  refine Eq.trans ?_ (ajR_cancel h P s s' H3 H4 c'' hι _ (essFT_comp φ t hφe hs)
    (Multiplicative.ofAdd ⟨_, hx t⟩)).symm
  exact (congrArg (ajA h P s s' H3 H4 _ _) (hsymm t)).symm

end Model

end KLOS.Neron.Spec.R2.L6

end
