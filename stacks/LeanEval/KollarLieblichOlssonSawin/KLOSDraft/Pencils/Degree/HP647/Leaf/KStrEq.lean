module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup

set_option maxSynthPendingDepth 3

/-!
# The structure morphism of a `KStr` is `f`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- Both structure morphisms agree (`S.compat`, injectivity of `Γ(X,⊤) → K(X)`). -/
theorem KStr_g_eq :
    letI := functionFieldAlgebra f
    ∀ S : KStr X k, S.g = f := by
  intro S
  letI := functionFieldAlgebra f
  have key : (Scheme.ΓSpecIso (.of k)).inv ≫ S.g.appTop =
      (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop := by
    ext c
    apply X.germToFunctionField_injective ⊤
    have h := S.compat c
    rw [h]
    rfl
  have key2 : S.g.appTop = f.appTop := by simpa using key
  have e1 := Scheme.toSpecΓ_naturality S.g
  have e2 := Scheme.toSpecΓ_naturality f
  rw [key2] at e1
  rw [← e2] at e1
  exact (cancel_mono _).1 e1

end KLOS.HP647.Leaf

end
