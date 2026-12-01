module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSTypeC

/-!
# Leaf `B2`: `B₂(q) ≅ C₂(q) = PSp₄(q)`

Done: `qs_typeC2_catalog_autCover` (`LargeField/QSTypeC.lean`).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

universe u

theorem qsr_leaf_B2 : QSRGoal.{u} (fun d => ∃ q, d.1 = .B 2 q) := by
  obtain ⟨K, M, h⟩ := qs_typeC2_catalog_autCover.{u}
  exact ⟨K, M, fun d ⟨q, hd⟩ hK S _ _ hS e => h d q (Or.inr hd) hK hS e⟩

end NikolovSegal.Quasisimple.LargeField.QSRest
