module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Nat2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Restr
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicardFibre

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: naturality of the restricted Abel–Jacobi map `ajR`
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
variable [CharZero k] {L L' : Type u} [Field L] [Field L']

theorem fibreIso_square (ψ : Localization.Away f'' →+* L) (ρ : L →+* L')
    (ψ'' : Localization.Away f'' →+* L') (hρ : ρ.comp ψ = ψ'') :
    (fibreIso π c' c'' _ hι ψ'').hom ≫ baseFibreMap c' π ρ
      (show ρ.comp (ψ.comp (algebraMap (Localization.Away f') (Localization.Away f''))) =
        ψ''.comp (algebraMap (Localization.Away f') (Localization.Away f'')) by rw [← hρ]; rfl) =
    baseFibreMap c'' π ρ hρ ≫ (fibreIso π c' c'' _ hι ψ).hom := by
  apply pullback.hom_ext
  · change _ ≫ baseFibreι c' π _ = _ ≫ baseFibreι c' π _
    rw [Category.assoc, Category.assoc, baseFibreMap_ι, fibreIso_hom_ι, fibreIso_hom_ι,
      baseFibreMap_ι]
  · change _ ≫ baseFibreπ c' π _ = _ ≫ baseFibreπ c' π _
    rw [Category.assoc, Category.assoc, baseFibreMap_π, reassoc_of% (fibreIso_hom_π π c' c'' _ hι ψ''),
      fibreIso_hom_π π c' c'' _ hι ψ, baseFibreMap_π]

theorem fibreIso_inv_square (ψ : Localization.Away f'' →+* L) (ρ : L →+* L') :
    baseFibreMap c' π ρ (show ρ.comp (ψ.comp (algebraMap (Localization.Away f') (Localization.Away f''))) =
        (ρ.comp ψ).comp (algebraMap (Localization.Away f') (Localization.Away f'')) from rfl) ≫
      (fibreIso π c' c'' _ hι ψ).inv =
    (fibreIso π c' c'' _ hι (ρ.comp ψ)).inv ≫ baseFibreMap c'' π ρ rfl := by
  have sq := fibreIso_square (π := π) (c' := c') c'' hι ψ ρ (ρ.comp ψ) rfl
  have := congrArg (fun z => (fibreIso π c' c'' _ hι (ρ.comp ψ)).inv ≫ z ≫
    (fibreIso π c' c'' _ hι ψ).inv) sq
  simpa using this

theorem ajR_natural_hx (ψ : Localization.Away f'' →+* L) (ρ : L →+* L')
    (x : picDegZero (baseFibreπ c'' π ψ)) (x' : picDegZero (baseFibreπ c'' π (ρ.comp ψ)))
    (hx : pullbackPicardHom (baseFibreMap c'' π ρ rfl) (x : (baseFibre c'' π ψ).picardGroup) =
      (x' : (baseFibre c'' π (ρ.comp ψ)).picardGroup)) :
    pullbackPicardHom (baseFibreMap c' π ρ rfl)
      (Multiplicative.toAdd ((eqv c'' hι ψ).symm (Multiplicative.ofAdd x))).1 =
      (Multiplicative.toAdd ((eqv c'' hι (ρ.comp ψ)).symm (Multiplicative.ofAdd x'))).1 := by
  refine (congrArg (fun z => pullbackPicardHom (baseFibreMap c' π ρ rfl) z)
    (eqv_symm_val c'' hι x)).trans (Eq.trans ?_ (eqv_symm_val c'' hι x').symm)
  rw [← hx]
  exact (pullbackPicardHom_comp_apply _ _ _).symm.trans
    ((congrArg (fun f => pullbackPicardHom f x.1)
      (fibreIso_inv_square c'' hι ψ ρ)).trans (pullbackPicardHom_comp_apply _ _ _))

theorem ajR_natural [IsDomain (Localization.Away f'')] (ψ : Localization.Away f'' →+* L)
    (hψ : EssFT ψ) (ρ : L →+* L') (ψ'' : Localization.Away f'' →+* L') (hψ'' : EssFT ψ'')
    (hρ : ρ.comp ψ = ψ'')
    (x : picDegZero (baseFibreπ c'' π ψ)) (x' : picDegZero (baseFibreπ c'' π ψ''))
    (hx : pullbackPicardHom (baseFibreMap c'' π ρ hρ) (x : (baseFibre c'' π ψ).picardGroup) =
      (x' : (baseFibre c'' π ψ'').picardGroup)) :
    ajR h P s s' H3 H4 c'' hι ψ'' hψ'' (Multiplicative.ofAdd x') =
      PtsAt.map (KLOS.MordellWeil.Weak.Spreading.restrictGrpObj (Localization.Away f'') 𝒥) ρ hρ (ajR h P s s' H3 H4 c'' hι ψ hψ (Multiplicative.ofAdd x)) := by
  subst hρ
  refine (restrictPts 𝒥 (ρ.comp ψ)).injective ?_
  have r1 := ajR_cancel h P s s' H3 H4 c'' hι (ρ.comp ψ) hψ'' (Multiplicative.ofAdd x')
  have r2 := KLOS.MordellWeil.Weak.Spreading.restrictPts_map 𝒥 ρ rfl
    (ajR h P s s' H3 H4 c'' hι ψ hψ (Multiplicative.ofAdd x))
  have r3 := ajR_cancel h P s s' H3 H4 c'' hι ψ hψ (Multiplicative.ofAdd x)
  refine r1.trans (Eq.trans ?_ (r2.trans (congrArg _ r3)).symm)
  exact ajCore_natural h P s s' H3 H4 (ψ.comp (algebraMap (Localization.Away f') (Localization.Away f'')))
    ρ (gdOf P s s' ψ) (gdOf P s s' (ρ.comp ψ)) (nz3 P s s' ψ).2.1 (nz3 P s s' ψ).2.2
    (essFT_comp _ ψ (essFT_alg_away P s s') hψ) (nz3 P s s' (ρ.comp ψ)).2.1 (nz3 P s s' (ρ.comp ψ)).2.2
    (essFT_comp _ (ρ.comp ψ) (essFT_alg_away P s s') hψ'') _ _
    (ajR_natural_hx c'' hι ψ ρ x x' hx)

end Model

end KLOS.Neron.Spec.R2.L6

end
