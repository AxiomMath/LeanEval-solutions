module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E1.Field
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E1.Algebra

set_option maxSynthPendingDepth 3

/-!
# Spreading out the group scheme `A_{K'}` (E1)

`exists_spreadData_of_fp`: the proof of the statement of `exists_spreadData` (EGA IV₃ 8.8.2, 8.9.1,
8.8.2.5), assembled from the descent to a finitely generated subring of `K'`
(`exists_model_field`) and the base change to `R[1/s]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak.Spreading

open KLOS.MordellWeil.Weak

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K']
  {R : Type u} [CommRing R] [IsDomain R] [Algebra R K'] [IsFractionRing R K']

theorem exists_spreadData_of_fp (A : Over (Spec (.of K))) [GrpObj A]
    (hA : FinitePresentation A.hom) :
    ∃ s : R, s ≠ 0 ∧ ∀ (R₁ : Type u) [CommRing R₁] [Algebra R R₁] [IsLocalization.Away s R₁]
      [Algebra R₁ K'] [IsScalarTower R R₁ K'],
      ∃ D : SpreadData K' R₁ A,
        LocallyOfFinitePresentation D.𝒢.hom ∧ QuasiCompact D.𝒢.hom ∧ QuasiSeparated D.𝒢.hom := by
  have hG : FinitePresentation (restrictGrpObj K' A).hom := E1.fp_pullback _ hA
  obtain ⟨j, X, gX, β, hX, hβ⟩ := exists_model_field (restrictGrpObj K' A) hG
  obtain ⟨s, hs0, hs⟩ := exists_denominator (R := R) (K' := K') j
  refine ⟨s, hs0, ?_⟩
  intro R₁ _ _ _ _ _
  obtain ⟨φ, hφ⟩ := exists_ringHom_adjoin j s hs R₁
  letI : Algebra (Algebra.adjoin ℤ (j : Set K')) R₁ := φ.toAlgebra
  haveI : IsScalarTower (Algebra.adjoin ℤ (j : Set K')) R₁ K' :=
    IsScalarTower.of_algebraMap_eq (fun b => (hφ b).symm)
  haveI := hβ
  have hfp : FinitePresentation (restrictGrpObj R₁ X).hom := E1.fp_pullback _ hX
  exact ⟨(spreadDataOfModel A X β).restrict R₁, hfp.1, hfp.2.1, hfp.2.2⟩

end KLOS.MordellWeil.Weak.Spreading

end
