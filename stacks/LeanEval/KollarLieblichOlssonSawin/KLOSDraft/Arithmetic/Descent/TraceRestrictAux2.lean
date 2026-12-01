module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxGeneric

set_option maxSynthPendingDepth 3

/-!
# Restriction of group-scheme data: auxiliary lemmas (2)

A compatibility of the pullback-composition isomorphism `Over.pullbackComp` with the first
projections, used in `TraceRestrictAux3`.

## Main results
* `KLOS.Descent.pullbackComp_hom_app_left_fst` : `Over.pullbackComp` commutes with the pullback
  projections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent

theorem pullbackComp_hom_app_left_fst {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (B : Over Z) :
    ((Over.pullbackComp f g).hom.app B).left ≫ pullback.fst _ f ≫ pullback.fst B.hom g =
      pullback.fst B.hom (f ≫ g) := by
  have h := conjugateEquiv_counit (Over.mapPullbackAdj (f ≫ g))
    ((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g)) (Over.mapComp f g).symm.hom B
  have h2 := congrArg (fun φ => φ.left) h
  simp only [Functor.comp_map, Over.map_map_left, Adjunction.comp_counit_app, Over.comp_left,
    Over.mapPullbackAdj_counit_app, Iso.symm_hom] at h2
  simp only [Over.homMk_left, Iso.symm_hom, Over.mapComp_inv_app_left, Category.id_comp] at h2
  exact h2

end KLOS.Descent
end
