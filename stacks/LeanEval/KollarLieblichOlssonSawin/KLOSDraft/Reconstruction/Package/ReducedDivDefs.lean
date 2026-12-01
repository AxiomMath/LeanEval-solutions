module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul

set_option maxSynthPendingDepth 3

/-!
# Charts of a divisor (definition shared by the `ReducedDiv*` files)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- `(U, g)` is a chart of `E`: `E + div g = 0` on the codimension-one points of `U`. -/
def Div.IsChart (E : Div X) (U : X.Opens) (g : X.functionField) : Prop :=
  g ≠ 0 ∧ ∀ Z : CodimOne X, Z.1 ∈ U → E Z + X.ord g Z.1 = 0

end KLOS

end
