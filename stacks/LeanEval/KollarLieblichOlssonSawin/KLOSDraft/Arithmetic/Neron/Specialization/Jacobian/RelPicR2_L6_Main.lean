module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Fam2

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: `modelAJ_of_poincare`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.L6

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts restrictPts' specAlg)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

theorem modelAJ_of_poincare_impl [CharZero k] (h : KLOS.Neron.Setting k U T j π) {f' : k[X]}
    (hf' : f' ≠ 0)
    {c' : Chart (j ≫ P1.toSpec k) f'}
    {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (P : PoincareData c' π 𝒥)
    (s : Localization.Away f') (hs : s ≠ 0)
    (H3 : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
      β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
      EssFT (β.comp (algebraMap (Localization.Away f') P.cov.B)) → GoodAt c' π 𝒥 P.PB β)
    (s' : Localization.Away f') (hs' : s' ≠ 0)
    (H4 : ∀ {L : Type u} [Field L] (β β' : P.cov.B →+* L) (ψ : Localization.Away f' →+* L)
        (hβ : β.comp (algebraMap (Localization.Away f') P.cov.B) = ψ)
        (hβ' : β'.comp (algebraMap (Localization.Away f') P.cov.B) = ψ),
        β (algebraMap (Localization.Away f') P.cov.B s') ≠ 0 →
        β' (algebraMap (Localization.Away f') P.cov.B s') ≠ 0 →
        ∀ b : PtsAt 𝒥 ψ, clsFor c' π 𝒥 P.PB β ψ hβ b = clsFor c' π 𝒥 P.PB β' ψ hβ' b) :
    ∃ (f'' : k[X]) (hf'' : f'' ≠ 0) (c'' : Chart (j ≫ P1.toSpec k) f'') (_ : c'.IsRestr c'')
      (J : Over (Spec (CommRingCat.of (Localization.Away f'')))) (_ : GrpObj J)
      (_ : IsCommMonObj J) (_ : IsAbelianScheme J),
      Nonempty (@ModelAJ k _ U T (j ≫ P1.toSpec k) f'' c'' π J _ (isDomain_away hf'')) := by
  haveI := isDomain_away hf'
  have ha : P.cov.a * s * s' ≠ 0 := mul_ne_zero (mul_ne_zero P.cov.ha hs) hs'
  obtain ⟨u, hu, g, hg, hginj, hloc⟩ := exists_away_model hf' _ ha
  have hf'' : f' * u ≠ 0 := mul_ne_zero hf' hu
  haveI := isDomain_away hf''
  letI : Algebra (Localization.Away f') (Localization.Away (f' * u)) := g.toAlgebra
  haveI := hloc
  let c'' : Chart (j ≫ P1.toSpec k) (f' * u) :=
    Chart.restrict c' u g hg rfl (P.cov.a * s * s')
  have hι : c''.ι = Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f')
    (Localization.Away (f' * u)))) ≫ c'.ι := rfl
  refine ⟨f' * u, hf'', c'', ⟨g, hg, hι⟩, restrictGrpObj (Localization.Away (f' * u)) 𝒥, inferInstance,
    KLOS.Neron.Spec.R2.L6.Ab.pullback_isCommMonObj (specAlg _ _) 𝒥,
    KLOS.Neron.Spec.R2.L6.Ab.isAbelianScheme_pullback (specAlg _ _) 𝒥, ⟨?_⟩⟩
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

end KLOS.Neron.Spec.R2.L6

end
