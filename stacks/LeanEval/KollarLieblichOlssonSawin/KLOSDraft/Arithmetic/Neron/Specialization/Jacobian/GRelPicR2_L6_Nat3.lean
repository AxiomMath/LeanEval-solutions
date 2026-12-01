module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_Nat2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_Restr

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: naturality of the restricted Abel–Jacobi map `ajR`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.L6

open KLOS.Neron.Spec.R2.L6 (specMap_comp_symm epi_specMap_of_field ptsMap_injective galois_comp_eq
  exists_pts_of_galois_fixed exists_galois_point exists_compositum exists_domain_factor_reg)

section Model

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts restrictPts' specAlg)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  (h : GSetting k Cb U T cb j π) {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] {c' : Chart (j ≫ cb) Ab'}
  {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥]
  (P : PoincareData c' π 𝒥)
  (s s' : Ab')
  (H3 : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
      β (algebraMap (Ab') P.cov.B s) ≠ 0 →
      EssFT (β.comp (algebraMap (Ab') P.cov.B)) → GoodAt c' π 𝒥 P.PB β)
  (H4 : ∀ {L : Type u} [Field L] (β β' : P.cov.B →+* L) (ψ : Ab' →+* L)
      (hβ : β.comp (algebraMap (Ab') P.cov.B) = ψ)
      (hβ' : β'.comp (algebraMap (Ab') P.cov.B) = ψ),
      β (algebraMap (Ab') P.cov.B s') ≠ 0 →
      β' (algebraMap (Ab') P.cov.B s') ≠ 0 →
      ∀ b : PtsAt 𝒥 ψ, clsFor c' π 𝒥 P.PB β ψ hβ b = clsFor c' π 𝒥 P.PB β' ψ hβ' b)
  {Ab'' : Type u} [CommRing Ab''] [Algebra k Ab''] [IsGBase k Ab''] [Algebra (Ab') (Ab'')]
  [IsLocalization.Away (P.cov.a * s * s') (Ab'')]
  (c'' : Chart (j ≫ cb) Ab'')
  (hι : c''.ι = Spec.map (CommRingCat.ofHom (algebraMap (Ab')
    (Ab''))) ≫ c'.ι)
variable [CharZero k] {L L' : Type u} [Field L] [Field L']

theorem fibreIso_square (ψ : Ab'' →+* L) (ρ : L →+* L')
    (ψ'' : Ab'' →+* L') (hρ : ρ.comp ψ = ψ'') :
    (fibreIso π c' c'' _ hι ψ'').hom ≫ baseFibreMap c' π ρ
      (show ρ.comp (ψ.comp (algebraMap (Ab') (Ab''))) =
        ψ''.comp (algebraMap (Ab') (Ab'')) by rw [← hρ]; rfl) =
    baseFibreMap c'' π ρ hρ ≫ (fibreIso π c' c'' _ hι ψ).hom := by
  apply pullback.hom_ext
  · change _ ≫ baseFibreι c' π _ = _ ≫ baseFibreι c' π _
    rw [Category.assoc, Category.assoc, baseFibreMap_ι, fibreIso_hom_ι, fibreIso_hom_ι,
      baseFibreMap_ι]
  · change _ ≫ baseFibreπ c' π _ = _ ≫ baseFibreπ c' π _
    rw [Category.assoc, Category.assoc, baseFibreMap_π, reassoc_of% (fibreIso_hom_π π c' c'' _ hι ψ''),
      fibreIso_hom_π π c' c'' _ hι ψ, baseFibreMap_π]

theorem ajR_natural [IsDomain (Ab'')] (ψ : Ab'' →+* L)
    (hψ : EssFT ψ) (ρ : L →+* L') (ψ'' : Ab'' →+* L') (hψ'' : EssFT ψ'')
    (hρ : ρ.comp ψ = ψ'')
    (x : picDegZero (baseFibreπ c'' π ψ)) (x' : picDegZero (baseFibreπ c'' π ψ''))
    (hx : pullbackPicardHom (baseFibreMap c'' π ρ hρ) (x : (baseFibre c'' π ψ).picardGroup) =
      (x' : (baseFibre c'' π ψ'').picardGroup)) :
    ajR h P s s' H3 H4 c'' hι ψ'' hψ'' (Multiplicative.ofAdd x') =
      PtsAt.map (KLOS.MordellWeil.Weak.Spreading.restrictGrpObj (Ab'') 𝒥) ρ hρ (ajR h P s s' H3 H4 c'' hι ψ hψ (Multiplicative.ofAdd x)) := by
  subst hρ
  apply (restrictPts 𝒥 (ρ.comp ψ)).injective
  rw [ajR_cancel h P s s' H3 H4 c'' hι (ρ.comp ψ) hψ'' (Multiplicative.ofAdd x'),
    KLOS.MordellWeil.Weak.Spreading.restrictPts_map 𝒥 ρ rfl,
    ajR_cancel h P s s' H3 H4 c'' hι ψ hψ (Multiplicative.ofAdd x)]
  have sq := fibreIso_square (π := π) (c' := c') c'' hι ψ ρ (ρ.comp ψ) rfl
  have sq2 : baseFibreMap c' π ρ (show ρ.comp (ψ.comp (algebraMap (Ab') (Ab''))) =
        (ρ.comp ψ).comp (algebraMap (Ab') (Ab'')) from rfl) ≫
      (fibreIso π c' c'' _ hι ψ).inv =
    (fibreIso π c' c'' _ hι (ρ.comp ψ)).inv ≫ baseFibreMap c'' π ρ rfl := by
    have := congrArg (fun z => (fibreIso π c' c'' _ hι (ρ.comp ψ)).inv ≫ z ≫
      (fibreIso π c' c'' _ hι ψ).inv) sq
    simpa using this
  have hx2 : pullbackPicardHom (baseFibreMap c' π ρ rfl)
      (Multiplicative.toAdd ((eqv c'' hι ψ).symm (Multiplicative.ofAdd x))).1 =
      (Multiplicative.toAdd ((eqv c'' hι (ρ.comp ψ)).symm (Multiplicative.ofAdd x'))).1 := by
    rw [eqv_symm_val, eqv_symm_val, ← hx, ← pullbackPicardHom_comp_apply,
      ← pullbackPicardHom_comp_apply, sq2]
  exact ajCore_natural h P s s' H3 H4 (ψ.comp (algebraMap (Ab') (Ab'')))
    ρ (gdOf P s s' ψ) (gdOf P s s' (ρ.comp ψ)) (nz3 P s s' ψ).2.1 (nz3 P s s' ψ).2.2
    (essFT_comp _ ψ (essFT_alg_away P s s') hψ) (nz3 P s s' (ρ.comp ψ)).2.1 (nz3 P s s' (ρ.comp ψ)).2.2
    (essFT_comp _ (ρ.comp ψ) (essFT_alg_away P s s') hψ'') _ _ hx2

end Model

end KLOS.Neron.Spec.G.R2.L6

end
