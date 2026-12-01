module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.SmallAut

/-!
# Leaf `TwA`: `²A_r(q) = PSU_{r+1}(q)`, `r ≥ 2`

Done: `U.qs_su_catalog_autCover_all`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

universe u

theorem qsr_leaf_TwA : QSRGoal.{u}
    (fun d => ∃ (r : ℕ) (q : TauCeti.PrimePower), d.1 = .twistedA r q) := by
  obtain ⟨K₀, M, h⟩ := U.qs_su_catalog_autCover_all.{u}
  refine ⟨K₀, M, fun d ⟨r, q, hd⟩ hK S _ _ hS e => ?_⟩
  obtain ⟨d', hv⟩ := d
  simp only at hd
  have hr : 2 ≤ r := by
    subst hd
    rw [TauCeti.LieTypeIndex.valid_iff, TauCeti.LieTypeIndex.inStandardRange_iff] at hv
    exact hv.1.1
  exact h ⟨d', hv⟩ r q hd hr hK hS e

end NikolovSegal.Quasisimple.LargeField.QSRest
