module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E1.Schemes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E1.OfModel

set_option maxSynthPendingDepth 3

/-!
# A finitely presented group scheme over a field descends to a finitely generated subring
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak.Spreading

open KLOS.MordellWeil.Weak

variable {K' : Type u} [Field K']

/-- A finitely presented group scheme `G` over `Spec K'` descends to a group scheme over
`Spec ℤ[j]`, for a finite subset `j ⊆ K'`, with an isomorphism of its base change with `G`
compatible with the group laws. -/
theorem exists_model_field (G : Over (Spec (.of K'))) [GrpObj G]
    (hG : FinitePresentation G.hom) :
    ∃ (j : Finset K') (X : Over (Spec (.of (Algebra.adjoin ℤ (j : Set K')))))
      (_ : GrpObj X) (β : restrictGrpObj K' X ≅ G),
      FinitePresentation X.hom ∧ IsMonHom β.hom := by
  letI : GrpObj (show Over (specAdjoinFinsetCone K').pt from G) := ‹GrpObj G›
  obtain ⟨k, X, g, β, hX, r1, r2, r3⟩ :=
    E1.exists_grp_model (specAdjoinFinsetDiagram K') (specAdjoinFinsetCone K')
      (isLimit_specAdjoinFinsetCone K') G hG
  refine ⟨k, X, g, β, hX, ?_⟩
  exact ⟨r1, r2⟩

end KLOS.MordellWeil.Weak.Spreading

end
