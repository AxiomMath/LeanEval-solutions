module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Leaf

/-!
# Leaf `TwD`: `²D_r(q) = PΩ⁻_{2r}(q)`, `r ≥ 4`

Needs: `AutCover` for `Spin⁻_{2r}(K)` plus `spinMinus_exists_section_of_central`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

universe u

theorem qsr_leaf_TwD : QSRGoal.{u} (fun d => ∃ (r : ℕ) (q : TauCeti.PrimePower), d.1 = .twistedD r q) := by
  obtain ⟨K, M, h⟩ := O.qs_typeO_twD_catalog.{u}
  exact ⟨K, M, fun d ⟨r, q, hd⟩ hK S _ _ hS e => h d r q hd (by
    obtain ⟨d, hv⟩ := d
    simp only at hd
    subst hd
    exact (TauCeti.LieTypeIndex.inStandardRange_iff _).mp ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1) hK hS e⟩

end NikolovSegal.Quasisimple.LargeField.QSRest
