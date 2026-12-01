module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Restrict

set_option maxSynthPendingDepth 3

/-!
# Spreading out an abelian variety: glue

* `SpreadData.restrict`: restricting spreading data to an `R₁`-algebra `R₂` over `K'`
  (base change adjunction).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec (PtsAt)

universe u

namespace KLOS.MordellWeil.Weak.Spreading

open KLOS.MordellWeil.Weak

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K']

/-- Restricting spreading data from `R₁` to an `R₁`-algebra `R₂` (base change). -/
def SpreadData.restrict {A : Over (Spec (.of K))} [GrpObj A] {R₁ : Type u} [CommRing R₁]
    [Algebra R₁ K'] (R₂ : Type u) [CommRing R₂] [Algebra R₁ R₂] [Algebra R₂ K']
    [IsScalarTower R₁ R₂ K'] (D : SpreadData K' R₁ A) : SpreadData K' R₂ A where
  𝒢 := restrictGrpObj R₂ D.𝒢
  gen :=
    { e := fun T _ _ =>
        (restrictPts' D.𝒢 (modelHomG K' R₂ T) (modelHomG K' R₁ T)
          (modelHom_comp_algebraMap T)).trans (D.gen.e T)
      natural := fun T T' _ _ _ _ ρ w => by
        simp only [MulEquiv.trans_apply]
        rw [restrictPts'_map D.𝒢 (modelHom_comp_algebraMap T) (modelHom_comp_algebraMap T')
          ρ.toRingHom _ _ w]
        exact D.gen.natural T T' ρ _ }

end KLOS.MordellWeil.Weak.Spreading

end
