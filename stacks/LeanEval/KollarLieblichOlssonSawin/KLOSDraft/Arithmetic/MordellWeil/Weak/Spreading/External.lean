module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2d.GeomIntegral
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.CommSpread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2b.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2c.Scheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2c.GenericFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E1.Final

set_option maxSynthPendingDepth 3

/-!
# Spreading out an abelian variety: EXTERNAL inputs (EGA IV₃ §8–§11)

Let `A/K` be an abelian variety, `K'/K` a field extension and `R` a Noetherian domain with
`Frac R = K'` (e.g. a model of a number field, or `k[X]_f` with `K' = k(X)`).  Since `A_{K'}` is of
finite presentation over `K' = colim_{s ≠ 0} R[1/s]`, the limit theorems of EGA IV₃ §8 spread it out:

* `exists_spreadData` (E1): there is `s ≠ 0` such that for `R₁ = R[1/s]` there is a group scheme
  `𝒢/Spec R₁` of finite presentation with generic fibre `A_{K'}`
  (EGA IV₃ 8.8.2 + 8.9.1 for the scheme, 8.8.2.5 for `μ, e, ι` and the group axioms (equality of
  two morphisms is detected at a finite stage); Stacks 01ZM, 01ZO, 01ZC, 0B8W).
* then, after shrinking `s` further, the properties of an abelian scheme spread out; each
  property is stable under base change, so the shrinkings combine: if it holds for `R[1/t₀]` it
  holds for all `R[1/t]` with `t₀ ∣ t` (and `R₁ → R[1/t]`):
  commutativity (`spread_comm`, EGA IV₃ 8.8.2.5),
  flatness (`spread_flat`, generic flatness EGA IV₂ 6.9.1 / Stacks 052B; `R` is a Noetherian domain),
  properness (`spread_proper`, EGA IV₃ 8.10.5 (xii) / Stacks 081F),
  geometrically integral (hence abelian variety) fibres (`spread_fibres`, EGA IV₃ 9.7.7 + 8.10.5).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak.Spreading

open KLOS.MordellWeil.Weak

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K']
  {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra R K'] [IsFractionRing R K']

/-- **(E1, EXTERNAL)** *Spreading out the group scheme* `A_{K'}` (EGA IV₃ 8.8.2, 8.9.1, 8.8.2.5):
there is `s ≠ 0` in `R` such that for `R₁ = R[1/s]` there is a group scheme `𝒢/Spec R₁` of finite
presentation (locally of finite presentation, quasi-compact, quasi-separated) with generic fibre
`A_{K'}`. -/
theorem exists_spreadData (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    [AlgebraicGeometry.IsAbelianVariety K A] :
    ∃ s : R, s ≠ 0 ∧ ∀ (R₁ : Type u) [CommRing R₁] [Algebra R R₁] [IsLocalization.Away s R₁]
      [Algebra R₁ K'] [IsScalarTower R R₁ K'],
      ∃ D : SpreadData K' R₁ A,
        LocallyOfFinitePresentation D.𝒢.hom ∧ QuasiCompact D.𝒢.hom ∧ QuasiSeparated D.𝒢.hom :=
  exists_spreadData_of_fp A ⟨inferInstance, inferInstance, inferInstance⟩

/-- **(E2a, EXTERNAL)** *Commutativity spreads* (EGA IV₃ 8.8.2.5: two morphisms of finitely presented schemes that agree on the generic fibre agree over some `R[1/t₀]`, hence over every `R[1/t]` with `t₀ ∣ t`). -/
theorem spread_comm (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    [AlgebraicGeometry.IsAbelianVariety K A] (s : R) (R₁ : Type u) [CommRing R₁] [Algebra R R₁]
    [IsLocalization.Away s R₁] [Algebra R₁ K'] [IsScalarTower R R₁ K']
    (D : SpreadData K' R₁ A) [LocallyOfFinitePresentation D.𝒢.hom] [QuasiCompact D.𝒢.hom]
    [QuasiSeparated D.𝒢.hom] :
    ∃ t₀ : R, t₀ ≠ 0 ∧ ∀ t : R, t₀ ∣ t → ∀ (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
      [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃] [Algebra R₃ K']
      [IsScalarTower R R₃ K'] [IsScalarTower R₁ R₃ K'],
      IsCommMonObj (restrictGrpObj R₃ D.𝒢) := by
  haveI := restrict_generic_isComm (K' := K') A R₁ D
  exact isComm_of_generic_isComm (K' := K') s R₁ D.𝒢

/-- **(E2b, EXTERNAL)** *Flatness spreads* (generic flatness: a finitely presented scheme over a Noetherian domain is flat over a nonempty open; EGA IV₂ 6.9.1, Stacks 052B). -/
theorem spread_flat (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    [AlgebraicGeometry.IsAbelianVariety K A] (s : R) (R₁ : Type u) [CommRing R₁] [Algebra R R₁]
    [IsLocalization.Away s R₁] [Algebra R₁ K'] [IsScalarTower R R₁ K']
    (D : SpreadData K' R₁ A) [LocallyOfFinitePresentation D.𝒢.hom] [QuasiCompact D.𝒢.hom]
    [QuasiSeparated D.𝒢.hom] :
    ∃ t₀ : R, t₀ ≠ 0 ∧ ∀ t : R, t₀ ∣ t → ∀ (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
      [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃] [Algebra R₃ K']
      [IsScalarTower R R₃ K'] [IsScalarTower R₁ R₃ K'],
      Flat (restrictGrpObj R₃ D.𝒢).hom := by
  obtain ⟨t₀, ht₀, h⟩ := E2b.exists_flat_pullback (R := R) (R₁ := R₁) s D.𝒢.hom
  exact ⟨t₀, ht₀, fun t ht R₃ _ _ _ _ _ _ _ _ => h t ht R₃⟩

/-- **(E2c, EXTERNAL)** *Properness spreads* (EGA IV₃ 8.10.5 (xii), Stacks 081F): the generic fibre `A_{K'}` is proper. -/
theorem spread_proper (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    [AlgebraicGeometry.IsAbelianVariety K A] (s : R) (R₁ : Type u) [CommRing R₁] [Algebra R R₁]
    [IsLocalization.Away s R₁] [Algebra R₁ K'] [IsScalarTower R R₁ K']
    (D : SpreadData K' R₁ A) [LocallyOfFinitePresentation D.𝒢.hom] [QuasiCompact D.𝒢.hom]
    [QuasiSeparated D.𝒢.hom] :
    ∃ t₀ : R, t₀ ≠ 0 ∧ ∀ t : R, t₀ ∣ t → ∀ (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
      [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃] [Algebra R₃ K']
      [IsScalarTower R R₃ K'] [IsScalarTower R₁ R₃ K'],
      IsProper (restrictGrpObj R₃ D.𝒢).hom := by
  have hs : s ≠ 0 := by
    rintro rfl
    have h1 : IsUnit (algebraMap R R₁ 0) := IsLocalization.Away.algebraMap_isUnit (S := R₁) 0
    rw [map_zero] at h1
    have h2 := congrArg (algebraMap R₁ K') (isUnit_zero_iff.mp h1)
    simp at h2
  obtain ⟨t₀, ht₀, H⟩ := E2c.exists_isProper_stage (R₁ := R₁) (K' := K') hs D.𝒢.hom
    (E2c.genericFibre_isProper A D)
  exact ⟨t₀, ht₀, fun t ht R₃ _ _ _ _ _ _ _ _ => H t ht R₃⟩

/-- **(E2d, EXTERNAL)** *Geometrically integral fibres spread* (EGA IV₃ 9.7.7; combined with properness the fibres are abelian varieties): all fibres of `𝒢|_{R[1/t]}` are abelian varieties. -/
theorem spread_fibres (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    [AlgebraicGeometry.IsAbelianVariety K A] (s : R) (R₁ : Type u) [CommRing R₁] [Algebra R R₁]
    [IsLocalization.Away s R₁] [Algebra R₁ K'] [IsScalarTower R R₁ K']
    (D : SpreadData K' R₁ A) [LocallyOfFinitePresentation D.𝒢.hom] [QuasiCompact D.𝒢.hom]
    [QuasiSeparated D.𝒢.hom] :
    ∃ t₀ : R, t₀ ≠ 0 ∧ ∀ t : R, t₀ ∣ t → ∀ (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
      [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃] [Algebra R₃ K']
      [IsScalarTower R R₃ K'] [IsScalarTower R₁ R₃ K'],
      ∀ x : Spec (.of R₃),
        AlgebraicGeometry.IsAbelianVariety ((Spec (.of R₃)).residueField x)
          ((Over.pullback ((Spec (.of R₃)).fromSpecResidueField x)).mapGrp.obj
            (.mk (restrictGrpObj R₃ D.𝒢))).X := by
  obtain ⟨t₁, ht₁, h₁⟩ := spread_geometricallyIntegral (R := R) (K' := K') A s R₁ D
  obtain ⟨t₂, ht₂, h₂⟩ := spread_proper (R := R) (K' := K') A s R₁ D
  refine ⟨t₁ * t₂, mul_ne_zero ht₁ ht₂, ?_⟩
  intro t ht R₃ _ _ _ _ _ _ _ _ x
  have hgi := h₁ t (dvd_trans (dvd_mul_right _ _) ht) R₃
  have hpr := h₂ t (dvd_trans (dvd_mul_left _ _) ht) R₃
  have hlfp : LocallyOfFinitePresentation (restrictGrpObj R₃ D.𝒢).hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd _ _))
  have hqc : QuasiCompact (restrictGrpObj R₃ D.𝒢).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd _ _))
  set B := (Over.pullback ((Spec (.of R₃)).fromSpecResidueField x)).mapGrp.obj
    (.mk (restrictGrpObj R₃ D.𝒢))
  have hgi' : GeometricallyIntegral B.X.hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd _ _))
  have hpr' : IsProper B.X.hom := inferInstanceAs (IsProper (pullback.snd _ _))
  have hft : LocallyOfFiniteType B.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  have hqc' : QuasiCompact B.X.hom := inferInstanceAs (QuasiCompact (pullback.snd _ _))
  haveI := hgi'; haveI := hpr'; haveI := hft; haveI := hqc'
  haveI : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  exact { }


end KLOS.MordellWeil.Weak.Spreading

end
