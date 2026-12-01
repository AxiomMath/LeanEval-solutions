module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3a
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3b
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3c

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- **(L3)** `poincare_dense_open_iso`, proved from L3a-c. -/
theorem poincare_dense_open_iso [CharZero k] (h : GSetting k Cb U T cb j π) {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] {c' : Chart (j ≫ cb) Ab'}
    {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (P : PoincareData c' π 𝒥) :
    ∃ s : Ab', s ≠ 0 ∧
      ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
        β (algebraMap (Ab') P.cov.B s) ≠ 0 →
        EssFT (β.comp (algebraMap (Ab') P.cov.B)) →
        GoodAt c' π 𝒥 P.PB β := by
  obtain ⟨s1, h1, H1⟩ := poincare_hom_deg0' h P
  obtain ⟨s2, h2, H2⟩ := poincare_injective' h P
  obtain ⟨s3, h3, H3⟩ := poincare_surjective' h P
  refine ⟨s1 * s2 * s3, mul_ne_zero (mul_ne_zero h1 h2) h3, fun {L} _ β hβ hE => ?_⟩
  simp only [map_mul, mul_ne_zero_iff] at hβ
  obtain ⟨⟨a, b⟩, c⟩ := hβ
  obtain ⟨d1, d2⟩ := H1 β a hE
  have e := H2 β b hE
  exact ⟨d1, d2, e, H3 β c hE d1 d2 e⟩
