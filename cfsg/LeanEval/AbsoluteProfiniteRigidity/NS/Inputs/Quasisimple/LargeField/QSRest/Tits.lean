module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal

/-!
# Leaf `Tits`: the Tits group `²F₄(2)'` (finite: `fieldOrder = 2`, so vacuous for large fields)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

universe u

theorem qsr_leaf_Tits : QSRGoal.{u} (fun d => d.1 = .tits) :=
  QSRGoal.of_bounded 2 fun d hd => by
    obtain ⟨d, hv⟩ := d
    simp only at hd
    subst hd
    simp [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_tits]

end NikolovSegal.Quasisimple.LargeField.QSRest
