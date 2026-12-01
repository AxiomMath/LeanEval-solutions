module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2d.Stage
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2d.Generic

set_option maxSynthPendingDepth 3

/-!
# Spreading out geometric integrality (E2d, EXTERNAL input)

The only genuinely external ingredient of `spread_fibres`: geometric integrality of the generic
fibre spreads to a neighbourhood of the generic point (EGA IV₃ 9.7.7 (geometrically irreducible
and geometrically reduced fibres), with 9.7.7(i), (iii) and the constructibility result 9.7.7:
the set of points where the fibre is geometrically integral is constructible and contains the
generic point of the integral base `Spec R₁`, hence contains a nonempty open `D(t₀)`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak.Spreading

open KLOS.MordellWeil.Weak

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K']
  {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra R K'] [IsFractionRing R K']

/-- **(E2d-core, EXTERNAL)** *Geometric integrality spreads* (EGA IV₃ 9.7.7 + 8.10.5; Stacks 0575,
0578, 05XB-ish): `𝒢/Spec R₁` is of finite presentation with geometrically integral generic fibre
`A_{K'}` (`A` an abelian variety); then `𝒢|_{R[1/t]} → Spec R[1/t]` is geometrically integral
for all `t` divisible by some `t₀ ≠ 0`.  Proof: the locus of `Spec R₁` where the fibre is
geometrically integral is constructible (EGA IV₃ 9.7.7) and contains the generic point (the generic
fibre is `A_{K'}`, geometrically integral since `A` is, Stacks 0BFB), hence contains a nonempty open,
which contains some `D(t₀)`. -/
theorem spread_geometricallyIntegral (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    [AlgebraicGeometry.IsAbelianVariety K A] (s : R) (R₁ : Type u) [CommRing R₁] [Algebra R R₁]
    [IsLocalization.Away s R₁] [Algebra R₁ K'] [IsScalarTower R R₁ K']
    (D : SpreadData K' R₁ A) [LocallyOfFinitePresentation D.𝒢.hom] [QuasiCompact D.𝒢.hom]
    [QuasiSeparated D.𝒢.hom] :
    ∃ t₀ : R, t₀ ≠ 0 ∧ ∀ t : R, t₀ ∣ t → ∀ (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
      [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃] [Algebra R₃ K']
      [IsScalarTower R R₃ K'] [IsScalarTower R₁ R₃ K'],
      GeometricallyIntegral (restrictGrpObj R₃ D.𝒢).hom := by
  have hs : s ≠ 0 := by
    rintro rfl
    have h1 : algebraMap R R₁ 0 = 0 := map_zero _
    have hu := IsLocalization.Away.algebraMap_isUnit (S := R₁) (0 : R)
    rw [h1] at hu
    have : (1 : K') = 0 := by
      have := hu.map (algebraMap R₁ K')
      simpa using this
    exact one_ne_zero this
  have hinj : Function.Injective (algebraMap R R₁) := by
    refine IsLocalization.injective R₁ (M := Submonoid.powers s) ?_
    exact powers_le_nonZeroDivisors_of_noZeroDivisors hs
  have hinj' : Function.Injective (algebraMap R₁ K') := by
    have hR : Function.Injective (algebraMap R K') := IsFractionRing.injective R K'
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers s) x
    have h1 : algebraMap R K' r = 0 := by
      rw [IsScalarTower.algebraMap_apply R R₁ K', ← hrm]
      simp [hx]
    have hr0 : r = 0 := hR (by simpa using h1)
    subst hr0
    simp only [map_zero] at hrm
    have hm : IsUnit (algebraMap R R₁ (m : R)) := IsLocalization.map_units R₁ m
    exact (hm.mul_left_eq_zero).mp hrm
  haveI : IsDomain R₁ := hinj'.isDomain _
  haveI : IsNoetherianRing R₁ := IsLocalization.isNoetherianRing (Submonoid.powers s) R₁ inferInstance
  haveI : IsFractionRing R₁ K' :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers s) R₁ K'
  obtain ⟨a, ha, H⟩ := E2d.exists_geometricallyIntegral_of_generic R₁ K' D.𝒢.hom
    (E2d.genericFibre_geometricallyIntegral A D)
  obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers s) a
  obtain ⟨n, hn⟩ := m.2
  have hm : IsUnit (algebraMap R R₁ (m : R)) := IsLocalization.map_units R₁ m
  have hr : r ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hrm
    exact ha ((hm.mul_left_eq_zero).mp hrm)
  refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
  intro t ht R₃ _ _ _ _ _ _ _ _
  have htu : IsUnit (algebraMap R R₃ t) := IsLocalization.Away.algebraMap_isUnit t
  have hrt : IsUnit (algebraMap R R₃ r) :=
    isUnit_of_dvd_unit (map_dvd _ (dvd_trans (dvd_mul_right _ _) ht)) htu
  have hst : IsUnit (algebraMap R R₃ s) :=
    isUnit_of_dvd_unit (map_dvd _ (dvd_trans (dvd_mul_left _ _) ht)) htu
  have hmt : IsUnit (algebraMap R R₃ (m : R)) := by
    rw [← hn, map_pow]; exact hst.pow n
  have hprod : algebraMap R₁ R₃ a * algebraMap R R₃ (m : R) = algebraMap R R₃ r := by
    have := congrArg (algebraMap R₁ R₃) hrm
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
    exact this
  have hu : IsUnit (algebraMap R₁ R₃ a) :=
    isUnit_of_mul_isUnit_left (hprod ▸ hrt)
  exact H R₃ hu

end KLOS.MordellWeil.Weak.Spreading

end
