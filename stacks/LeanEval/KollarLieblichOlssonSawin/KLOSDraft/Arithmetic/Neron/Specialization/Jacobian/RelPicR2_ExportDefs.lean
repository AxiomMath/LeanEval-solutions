module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJModel

set_option maxSynthPendingDepth 3

/-!
# Definitions for the export theorem

The rigidification map `σ' × id : J ⟶ T_{A'} ×_{A'} J` (split off `RelPicR2_Export` to avoid an import
cycle with the generalised-base proof).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.Export

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- The closed immersion `σ' × id : J ⟶ T_{A'} ×_{A'} J`. -/
def rigidMap {f' : k[X]} (c' : Chart (j ≫ P1.toSpec k) f')
    (J : Over (Spec (CommRingCat.of (Localization.Away f')))) [GrpObj J]
    (σ' : Spec (CommRingCat.of (Localization.Away f')) ⟶ T)
    (hσ' : σ' ≫ π = c'.ι) :
    (restrictGrpObj (Localization.Away f') J).left ⟶
      prodScheme c' π J (Localization.Away f') :=
  pullback.lift
    (pullback.lift ((restrictGrpObj (Localization.Away f') J).hom ≫ σ')
      (restrictGrpObj (Localization.Away f') J).hom (by
        rw [Category.assoc, hσ']; simp))
    (𝟙 _) (by rw [pullback.lift_snd, Category.id_comp])

end KLOS.Neron.Spec.R2.Export

end
