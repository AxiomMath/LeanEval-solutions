module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LeanEval.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective

set_option maxSynthPendingDepth 3

/-!
# Consequences of the LeanEval hypotheses

A normal (`IsNormalScheme`) irreducible scheme is integral.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

theorem isIntegral_of_isNormalScheme (X : Scheme.{u}) [IrreducibleSpace X]
    (hX : IsNormalScheme X) : IsIntegral X := by
  have : IsReduced X := by
    have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
      have := (hX x).1
      infer_instance
    exact isReduced_of_isReduced_stalk X
  exact isIntegral_of_irreducibleSpace_of_isReduced X

/-- A scheme projective over a field is (locally) noetherian. -/
theorem isLocallyNoetherian_of_isProjectiveHom {X : Scheme.{u}} {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) (hf : IsProjectiveHom f) : IsLocallyNoetherian X :=
  isLocallyNoetherian_of_isProjectiveHom' hf

end KLOS

end
