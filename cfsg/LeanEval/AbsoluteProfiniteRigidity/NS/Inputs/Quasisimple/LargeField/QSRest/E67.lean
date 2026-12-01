module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.E67

/-!
# Leaf `E67`: `E₆(q)`, `E₇(q)`

Done: `QS.qs_E67_catalog_autCover_univ` (`LargeField/QS/E67.lean`).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

universe u

theorem qsr_leaf_E67 : QSRGoal.{u} (fun d => (∃ q, d.1 = .E6 q) ∨ (∃ q, d.1 = .E7 q)) := by
  obtain ⟨K, M, h⟩ := QS.qs_E67_catalog_autCover_univ.{u}
  exact ⟨K, M, fun d hd hK S _ _ hS e => h d hd S hS e hK⟩

end NikolovSegal.Quasisimple.LargeField.QSRest
