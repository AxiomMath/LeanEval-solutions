module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3a
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3b
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3c

set_option maxSynthPendingDepth 3

/-!
# Decomposition of the dense-open iso step (L3) of route R2

`poincare_dense_open_iso` is proved here from the three steps (in `RelPicL3a`, `RelPicL3b`,
`RelPicL3c`):

* `poincare_hom_deg0'` : homomorphism + degree `0` (triviality of `N` on fibres, as in
  `pic_trivial_on_fibres` with base `𝒥_B ×_B 𝒥_B`);
* `poincare_injective'` : injectivity (closed subgroup `K` with trivial generic fibre + Chevalley);
* `poincare_surjective'` : surjectivity, given the first two (dimension count of abelian varieties).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

namespace KLOS.Neron.Spec.R2

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- **(L3)** `poincare_dense_open_iso`, proved from L3a-c. -/
theorem poincare_dense_open_iso [CharZero k] (h : Setting k U T j π) {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
    {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (P : PoincareData c' π 𝒥) :
    ∃ s : Localization.Away f', s ≠ 0 ∧
      ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
        β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
        EssFT (β.comp (algebraMap (Localization.Away f') P.cov.B)) →
        GoodAt c' π 𝒥 P.PB β := by
  have hf' : f' ≠ 0 := by
    rintro rfl
    have hu : IsUnit (algebraMap k[X] (Localization.Away (0 : k[X])) 0) :=
      IsLocalization.Away.algebraMap_isUnit 0
    rw [map_zero, isUnit_zero_iff] at hu
    haveI := subsingleton_of_zero_eq_one hu
    exact P.cov.ha (Subsingleton.elim _ _)
  haveI := isDomain_away hf'
  obtain ⟨s1, h1, H1⟩ := poincare_hom_deg0' h P
  obtain ⟨s2, h2, H2⟩ := poincare_injective' h P
  obtain ⟨s3, h3, H3⟩ := poincare_surjective' h P
  refine ⟨s1 * s2 * s3, mul_ne_zero (mul_ne_zero h1 h2) h3, fun {L} _ β hβ hE => ?_⟩
  simp only [map_mul, mul_ne_zero_iff] at hβ
  obtain ⟨⟨a, b⟩, c⟩ := hβ
  obtain ⟨d1, d2⟩ := H1 β a hE
  have e := H2 β b hE
  exact ⟨d1, d2, e, H3 β c hE d1 d2 e⟩
