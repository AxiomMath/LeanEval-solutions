module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Leaf
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.D4Spin

/-!
# Leaf `D`: `D_r(q) = PΩ⁺_{2r}(q)`, `r ≥ 4`

Needs: `AutCover` for `Spin⁺_{2r}(K)` plus `spinPlus_exists_section_of_central` (`K ≥ 4`).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

universe u

/-- `D₄(q)` (triality; not covered by the uniform orthogonal route, `n ≥ 5` needed there). -/
theorem qsr_leaf_D4 : QSRGoal.{u} (fun d => ∃ (q : TauCeti.PrimePower), d.1 = .D 4 q) :=
  QS.qsr_leaf_D4_spin.{u}

theorem qsr_leaf_D : QSRGoal.{u} (fun d => ∃ (r : ℕ) (q : TauCeti.PrimePower), d.1 = .D r q) := by
  obtain ⟨K, M, h⟩ := O.qs_typeO_D_catalog.{u}
  have h5 : QSRGoal.{u} (fun d => ∃ (r : ℕ) (q : TauCeti.PrimePower), d.1 = .D r q ∧ 5 ≤ r) :=
    ⟨K, M, fun d ⟨r, q, hd, hr⟩ hK S _ _ hS e => h d r q hd hr hK hS e⟩
  refine QSRGoal.mono (fun d ⟨r, q, hd⟩ => ?_) (h5.or qsr_leaf_D4.{u})
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hr := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1
  by_cases h4 : r = 4
  · subst h4; exact Or.inr ⟨q, rfl⟩
  · exact Or.inl ⟨r, q, rfl, by omega⟩

end NikolovSegal.Quasisimple.LargeField.QSRest
