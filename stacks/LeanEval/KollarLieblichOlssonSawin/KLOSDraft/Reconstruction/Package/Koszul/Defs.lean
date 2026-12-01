module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge

set_option maxSynthPendingDepth 3

/-!
# Definitions for the Koszul argument (KLOS 3.3.11, 3.3.12)

The support of the base scheme `B = Z(f) ∩ Z(g)` of a pair of sections, and the closed immersion
`Z(g) ⟶ X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

/-- The common zeros of two sections of `𝒪(E)`: the support of `B = Z(f) ∩ Z(g)`. -/
def SheafModel.baseSupport (Mo : SheafModel S E) (f g : L κ E) : Set X :=
  (zeroScheme X Mo.M (Mo.e f)).support ∩ (zeroScheme X Mo.M (Mo.e g)).support

/-- The closed immersion `Z(g) ⟶ X` of the zero scheme of a section. -/
def SheafModel.zeroι (Mo : SheafModel S E) (g : L κ E) : Mo.zero g ⟶ X :=
  (zeroScheme X Mo.M (Mo.e g)).subschemeι

end KLOS

end
