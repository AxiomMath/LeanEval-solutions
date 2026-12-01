module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSTypeC

/-!
# Leaf `CB`: `C_r` (`r ≥ 3`) and `B_r` in even characteristic (`r ≥ 3`)

Done: `qs_typeC_catalog_autCover` (`LargeField/QSTypeC.lean`).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

universe u

theorem qsr_leaf_CB : QSRGoal.{u}
    (fun d => ∃ (r : ℕ) (q : TauCeti.PrimePower),
      (d.1 = .C r q ∨ (d.1 = .B r q ∧ q.p = 2)) ∧ 3 ≤ r) := by
  obtain ⟨K, M, h⟩ := qs_typeC_catalog_autCover.{u}
  exact ⟨K, M, fun d ⟨r, q, hd, hr⟩ hK S _ _ hS e => h d r q hd hr hK hS e⟩

end NikolovSegal.Quasisimple.LargeField.QSRest
