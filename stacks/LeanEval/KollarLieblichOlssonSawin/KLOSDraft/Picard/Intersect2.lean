module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import StacksFrontier.AlgebraicGeometry.Surfaces.AutomorphismIntersectionGrowth

set_option maxSynthPendingDepth 3

/-!
# Intersection numbers `(L₁ · L₂)` on a proper surface (split out of `Hodge.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS

section Intersect

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- The intersection number `(L₁ · L₂)` of two invertible sheaves on a proper surface. -/
def intersect2 (f : X ⟶ Spec (.of k)) [IsProper f] (hd : topologicalKrullDim X ≤ 2)
    (L₁ L₂ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₁]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₂] : ℤ :=
  letI : ∀ j : Fin 2, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (![L₁, L₂] j) :=
    fun j => by fin_cases j <;> assumption
  intersectionNumber k f (𝟙 X) 2 hd ![L₁, L₂]

/-- **Node H0 (symmetry).** `(L₁ · L₂) = (L₂ · L₁)`: the defining alternating sum is symmetric
under swapping the two factors (reindexing the subsets of `Fin 2`). -/
theorem intersect2_comm (f : X ⟶ Spec (.of k)) [IsProper f] (hd : topologicalKrullDim X ≤ 2)
    (L₁ L₂ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₁]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₂] :
    intersect2 f hd L₁ L₂ = intersect2 f hd L₂ L₁ :=
  AlgebraicGeometry.intersectionNumber_vecCons_comm k f hd L₁ L₂

end Intersect

end KLOS

end
