module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseDualityOfUnit

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# `Ext^q_{S̄}(j_! F, j_! G) ≅ Ext^q_S(F, G)` for an open immersion `j : S → S̄`

Leaf 4 of the Artin vanishing route (see `ArtinVanishing.lean`): `j_! ⊣ j⁻¹` with invertible unit
(`j` an open immersion), so `j_!` is bijective on `Ext`
(`Stacks.ExtAdjunction.mapExtAddHom_bijective`).  Pattern of `LisseDualityOfUnit.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  Stacks.EtaleCohomology

universe u

namespace DirichletWeylBound.CharSum.PV

attribute [local instance] moduleCat_hasLimitsOfSize

attribute [-instance] AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives

/-- **`Ext^q_{S̄}(j_! F, j_! G) ≅ Ext^q_S(F, G)`** for an open immersion `j : S → S̄`
(`j_! ⊣ j⁻¹`, `j_!` fully faithful): the map `y ↦ j_! y` is bijective. -/
theorem bijective_mapExtAddHom_extensionByZero (Λ : Type) [CommRing Λ]
    {S Sb : Scheme.{u}} (j : S ⟶ Sb) [IsOpenImmersion j]
    (F G : EtaleModules.{u, 0} Λ S) (q : ℕ) :
    Function.Bijective
      ((etaleModuleExtensionByZero.{u, 0} Λ j).mapExtAddHom F G q) :=
  Stacks.ExtAdjunction.mapExtAddHom_bijective
    (etaleModuleExtensionByZeroAdj.{u, 0} Λ j) F G q

end DirichletWeylBound.CharSum.PV
