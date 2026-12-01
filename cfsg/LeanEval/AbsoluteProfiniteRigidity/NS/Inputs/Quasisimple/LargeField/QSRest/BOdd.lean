module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Leaf

/-!
# Leaf `BOdd`: `B_r(q) = Ω_{2r+1}(q)`, `q` odd, `r ≥ 3`

Needs: `AutCover` for `Spin_{2r+1}(K)` (orthogonal block, `AutForm/Orthogonal.lean`) plus `spinOdd_exists_section_of_central`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

universe u

theorem qsr_leaf_BOdd : QSRGoal.{u} (fun d => ∃ (r : ℕ) (q : TauCeti.PrimePower), d.1 = .B r q ∧ q.p ≠ 2 ∧ 3 ≤ r) := by
  obtain ⟨K, M, h⟩ := O.qs_typeO_B_catalog.{u}
  exact ⟨K, M, fun d ⟨r, q, hd, hp, hr⟩ hK S _ _ hS e => h d r q hd hp hr hK hS e⟩

end NikolovSegal.Quasisimple.LargeField.QSRest
