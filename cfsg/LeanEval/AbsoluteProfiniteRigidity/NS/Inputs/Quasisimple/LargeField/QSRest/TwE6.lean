module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.TwE6

/-!
# Leaf `TwE6`: `²E₆(q)`

Done: `qs_twE6_catalog_autCover` (`LargeField/QS/TwE6.lean`).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

universe u

theorem qsr_leaf_TwE6 : QSRGoal.{u} (fun d => ∃ q, d.1 = .twistedE6 q) := by
  obtain ⟨K, M, h⟩ := QS.qs_twE6_catalog_autCover.{u}
  exact ⟨K, M, fun d hd hK S _ _ hS e => h d hd S hS e hK⟩

end NikolovSegal.Quasisimple.LargeField.QSRest
