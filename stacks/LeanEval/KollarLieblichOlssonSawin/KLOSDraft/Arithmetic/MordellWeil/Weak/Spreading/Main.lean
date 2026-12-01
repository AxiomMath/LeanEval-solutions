module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Glue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.SubGlue

set_option maxSynthPendingDepth 3

/-!
# Spreading out an abelian variety: assembly

* `exists_abelianScheme_spread_general`: for a Noetherian domain `R` with fraction field `K'`
  (an `R`-algebra) and an abelian variety `A/K` with `K'/K` a field extension, there is `s ≠ 0`
  such that for every localization `R₁ = R[1/s]` (with `K'` an `R₁`-algebra compatibly) there is an
  abelian scheme `𝒜/Spec R₁` with generic fibre `A_{K'}`.
* `exists_abelianScheme_spread_aux`: the version for models `R ⊆ K'` (`Subalgebra ℤ K'`), used for
  `KLOS.MordellWeil.Weak.exists_abelianScheme_spread`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak.Spreading

open KLOS.MordellWeil.Weak

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K']

/-- **General spreading out of an abelian variety** (EGA IV₃ §8–§11).  `R` is a Noetherian domain
with `Frac R = K'`, e.g. a model of a number field or `k[X]_f` with `K' = k(X)`. -/
theorem exists_abelianScheme_spread_general
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra R K']
    [IsFractionRing R K'] (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    [AlgebraicGeometry.IsAbelianVariety K A] :
    ∃ s : R, s ≠ 0 ∧ ∀ (R₁ : Type u) [CommRing R₁] [Algebra R R₁] [IsLocalization.Away s R₁]
      [Algebra R₁ K'] [IsScalarTower R R₁ K'],
      ∃ (𝒜 : Over (Spec (.of R₁))) (_ : GrpObj 𝒜) (_ : IsCommMonObj 𝒜) (_ : IsAbelianScheme 𝒜),
        Nonempty (GenericFibreG K' R₁ 𝒜 A) := by
  obtain ⟨s, hs, H⟩ := exists_spreadData (R := R) (K' := K') A
  have hsK : IsUnit (algebraMap R K' s) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective R K')).2 hs)
  letI : Algebra (Localization.Away s) K' := (IsLocalization.Away.lift s hsK).toAlgebra
  haveI : IsScalarTower R (Localization.Away s) K' := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.lift]
  obtain ⟨D, h1, h2, h3⟩ := H (Localization.Away s)
  obtain ⟨ta, hta, ha⟩ := spread_comm A s (Localization.Away s) D
  obtain ⟨tb, htb, hb⟩ := spread_flat A s (Localization.Away s) D
  obtain ⟨tc, htc, hc⟩ := spread_proper A s (Localization.Away s) D
  obtain ⟨td, htd, hd⟩ := spread_fibres A s (Localization.Away s) D
  refine ⟨s * (ta * tb * tc * td), mul_ne_zero hs
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hta htb) htc) htd), ?_⟩
  intro R₃ _ _ _ _ _
  have hu : IsUnit (algebraMap R R₃ s) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := R₃) (s * (ta * tb * tc * td))
    rw [map_mul] at this
    exact isUnit_of_mul_isUnit_left this
  letI : Algebra (Localization.Away s) R₃ := (IsLocalization.Away.lift s hu).toAlgebra
  haveI : IsScalarTower R (Localization.Away s) R₃ := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.lift]
  haveI : IsScalarTower (Localization.Away s) R₃ K' := IsScalarTower.of_algebraMap_eq fun x => by
    have := IsLocalization.ringHom_ext (Submonoid.powers s)
      (j := algebraMap (Localization.Away s) K')
      (k := (algebraMap R₃ K').comp (algebraMap (Localization.Away s) R₃))
      (by ext y; simp [← IsScalarTower.algebraMap_apply])
    exact RingHom.congr_fun this x
  have hcomm := ha (s * (ta * tb * tc * td)) ⟨s * (tb * tc * td), by ring⟩ R₃
  have hflat := hb (s * (ta * tb * tc * td)) ⟨s * (ta * tc * td), by ring⟩ R₃
  have hprop := hc (s * (ta * tb * tc * td)) ⟨s * (ta * tb * td), by ring⟩ R₃
  have hfib := hd (s * (ta * tb * tc * td)) ⟨s * (ta * tb * tc), by ring⟩ R₃
  haveI := h1
  haveI : LocallyOfFinitePresentation (restrictGrpObj R₃ D.𝒢).hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd _ _))
  refine ⟨restrictGrpObj R₃ D.𝒢, inferInstance, hcomm, ?_, ⟨(D.restrict R₃).gen⟩⟩
  exact { toFlat := hflat, toIsProper := hprop, fibre_isAbelianVariety := hfib }

/-- The version for models `R ⊆ K'`. -/
theorem exists_abelianScheme_spread_aux (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    [IsAbelianVariety K A] (R : Subalgebra ℤ K') [IsModel R] :
    ∃ R₁ : Subalgebra ℤ K', IsModel R₁ ∧ R ≤ R₁ ∧
      (∃ s : K', s ≠ 0 ∧ s ∈ R ∧ s⁻¹ ∈ R₁ ∧ ∀ x ∈ R₁, ∃ (n : ℕ) (r : K'), r ∈ R ∧ x = r / s ^ n) ∧
      ∃ (𝒜 : Over (Spec (.of R₁))) (_ : GrpObj 𝒜) (_ : IsCommMonObj 𝒜) (_ : IsAbelianScheme 𝒜),
        Nonempty (GenericFibre R₁ 𝒜 A) := by
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨s, hs, H⟩ := exists_abelianScheme_spread_general (R := R) (K' := K') A
  have hsK : (s : K') ≠ 0 := fun h => hs (Subtype.ext h)
  obtain ⟨R₁, hR₁⟩ := exists_invertAt R (s : K') hsK s.2
  letI : Algebra R R₁ := (Subalgebra.inclusion hR₁.le).toRingHom.toAlgebra
  have hc : ∀ x : R, ((algebraMap R R₁ x : R₁) : K') = (x : K') := fun x => rfl
  haveI : IsLocalization.Away s R₁ := isLocalization_of_invertAt hR₁ hc
  haveI : IsScalarTower R R₁ K' := isScalarTower_of_compat hc
  haveI := isModel_of_invertAt hR₁
  obtain ⟨𝒜, g, c, ab, ⟨gf⟩⟩ := H R₁
  exact ⟨R₁, inferInstance, hR₁.le, ⟨s, hR₁.1, hR₁.2.1, hR₁.2.2.1, hR₁.2.2.2.2⟩, 𝒜, g, c, ab,
    ⟨gf.toSub⟩⟩

end KLOS.MordellWeil.Weak.Spreading

end
