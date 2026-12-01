module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Defs
public import StacksFrontier.AlgebraicGeometry.Cohomology.CechKunneth.KunnethFormula

set_option maxSynthPendingDepth 3

/-!
# Slices `X × {y}` and `{x} × Y` of `X × Y` (split out of `PicZeroBaseChange.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-- The slice `X × {y} ⟶ X × Y`. -/
def sliceX {X : Ob L} (Y : Ob L) (y : 𝟙_ (Ob L) ⟶ Y) : X ⟶ X ⊗ Y := lift (𝟙 X) (toUnit X ≫ y)

/-- The slice `{x} × Y ⟶ X × Y`. -/
def sliceY (X : Ob L) {Y : Ob L} (x : 𝟙_ (Ob L) ⟶ X) : Y ⟶ X ⊗ Y := lift (toUnit Y ≫ x) (𝟙 Y)

end KLOS.AV

end
