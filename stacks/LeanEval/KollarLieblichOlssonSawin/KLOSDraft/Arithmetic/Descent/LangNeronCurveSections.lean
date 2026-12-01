module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.RingTheory.KrullDimLEOne

set_option maxSynthPendingDepth 3

/-!
# Sections of an abelian scheme over a localization of a Dedekind-type base

For `A` a Noetherian integrally closed domain of dimension `≤ 1` and `J/Spec A` an abelian scheme,
sections of `J` over `A` and over any localization `A'` of `A` (at a submonoid of non-zero-divisors)
are both the `K`-points, `K = Frac A` (`E123.sections_bijective_of_dim_le_one`), so restriction
`J(A) → J(A')` is bijective.  Used to move the quasi-surjectivity `hqs` of the Lang–Néron cover between
charts (`exists_pullback_homs`, `RelJacCover.ofGen`, `exists_spread_homs`, `hasSTDatum_of_cover`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron.Spec

universe u

namespace KLOS.Descent

/-- **Restriction of sections to a localization is bijective** for an abelian scheme over a
Noetherian integrally closed domain of dimension `≤ 1`.

Proof: `A'` is again Noetherian, integrally closed (`IsLocalization` preserves both:
`IsLocalization.isNoetherianRing`, `IsIntegrallyClosed.of_isLocalization`/`isIntegrallyClosed_of_isLocalization`),
of dimension `≤ 1`, with the same fraction field `K`.  Compose with `PtsAt.ofSection` to `K`-points:
`ofSection_{A'→K} ∘ sectionsRestrict = ofSection_{A→K}` (`ptsPullback_ofSection_sectionsRestrict`), and
both `ofSection` maps are bijective (`E123.sections_bijective_of_dim_le_one`; `baseChangeOver ι J` is an
abelian scheme over `A'`, `isAbelianScheme_pullback`). -/
theorem sectionsRestrict_bijective {A A' : Type u} [CommRing A] [CommRing A'] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [Ring.KrullDimLE 1 A] [Algebra A A']
    (M : Submonoid A) (hM : M ≤ nonZeroDivisors A) [IsLocalization M A']
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] :
    Function.Bijective (sectionsRestrict (algebraMap A A') J) := by
  haveI : Nontrivial A := inferInstance
  haveI : IsDomain A' := IsLocalization.isDomain_of_le_nonZeroDivisors (M := M) A' hM
  haveI : IsNoetherianRing A' := IsLocalization.isNoetherianRing M A' inferInstance
  haveI : IsIntegrallyClosed A' := isIntegrallyClosed_of_isLocalization A' M hM
  haveI : Ring.KrullDimLE 1 A' := Ring.KrullDimLE.of_localization M
  let K := FractionRing A
  letI : Algebra A' K := (IsLocalization.lift (M := M) (S := A') (g := algebraMap A K)
    (fun y => IsLocalization.map_units K (⟨y.1, hM y.2⟩ : nonZeroDivisors A))).toAlgebra
  haveI : IsScalarTower A A' K := IsScalarTower.of_algebraMap_eq fun x => by
    show _ = (IsLocalization.lift _ (algebraMap A A' x) : K) 
    simp [IsLocalization.lift_eq]
  haveI : IsFractionRing A' K := IsFractionRing.isFractionRing_of_isLocalization M A' K hM
  letI := KLOS.Descent.pullback_isCommMonObj (Spec.map (CommRingCat.ofHom (algebraMap A A'))) J
  haveI := KLOS.Descent.isAbelianScheme_pullback
    (Spec.map (CommRingCat.ofHom (algebraMap A A'))) J
  have h1 := E123.sections_bijective_of_dim_le_one A K J
  have h2 := E123.sections_bijective_of_dim_le_one A' K (baseChangeOver (algebraMap A A') J)
  have hc : ∀ x, (ptsPullback (algebraMap A A') J (algebraMap A' K)
      (PtsAt.ofSection (baseChangeOver (algebraMap A A') J) (algebraMap A' K)
        (sectionsRestrict (algebraMap A A') J x))) =
      (PtsAt.ofSection J ((algebraMap A' K).comp (algebraMap A A')) x) := fun x =>
    ptsPullback_ofSection_sectionsRestrict _ J _ x
  have hK : (algebraMap A' K).comp (algebraMap A A') = algebraMap A K := by
    ext x; exact (IsScalarTower.algebraMap_apply A A' K x).symm
  have h3 : Function.Bijective (PtsAt.ofSection J ((algebraMap A' K).comp (algebraMap A A')) :
      Sections J → _) := by
    rw [hK]; exact h1
  have h4 : Function.Bijective (fun x => ptsPullback (algebraMap A A') J (algebraMap A' K)
      (PtsAt.ofSection (baseChangeOver (algebraMap A A') J) (algebraMap A' K)
        (sectionsRestrict (algebraMap A A') J x))) := by
    have : (fun x => ptsPullback (algebraMap A A') J (algebraMap A' K)
      (PtsAt.ofSection (baseChangeOver (algebraMap A A') J) (algebraMap A' K)
        (sectionsRestrict (algebraMap A A') J x))) =
        PtsAt.ofSection J ((algebraMap A' K).comp (algebraMap A A')) := funext hc
    rw [this]; exact h3
  have h5 : Function.Bijective (ptsPullback (algebraMap A A') J (algebraMap A' K)) :=
    (ptsPullback (algebraMap A A') J (algebraMap A' K)).bijective
  have h6 : Function.Bijective ((PtsAt.ofSection (baseChangeOver (algebraMap A A') J)
      (algebraMap A' K)) ∘ sectionsRestrict (algebraMap A A') J) :=
    (Function.Bijective.of_comp_iff' h5 _).1 h4
  exact (Function.Bijective.of_comp_iff' h2 _).1 h6
