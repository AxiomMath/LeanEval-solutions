module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Bridge
public import CFSG.LieType.Steinberg.CentralExt.F4E8Multiplier

/-!
# Leaf `E8`: `E₈(q)`

`E₈(q)` is centrally closed for `q ≥ 5` (`e8_exists_section_of_central`), so a perfect `S` with
`S/Z(S) ≃* E₈(q)` is `E₈(q)` itself, and `lie_autCover_E` applies.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

open TauCeti CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

universe u

theorem qsr_leaf_E8 : QSRGoal.{u} (fun d => ∃ q, d.1 = .E8 q) := by
  obtain ⟨K₀, M, h⟩ := E.lie_autCover_E
  refine ⟨max K₀ 4, M, fun d ⟨q, hq⟩ hK S _ _ hS e => ?_⟩
  have hE := h d (Or.inr (Or.inr ⟨q, hq⟩)) (lt_of_le_of_lt (le_max_left _ _) hK)
  have hnab := lie_isNonabSimple d
  haveI := hnab.1
  haveI := hnab.2.1
  obtain ⟨d, hv⟩ := d
  simp only at hq
  subst hq
  obtain ⟨K, _, _, hKc, -, ⟨f⟩⟩ := CFSG.LieType.SeitzGeneration.exists_catEquiv_adjointGroup
    (CFSG.TauCetiBridge.Even.chevalleyBridgesAll).e8 q hv
  have hcard : Nat.card K = ValidLieTypeIndex.fieldOrder ⟨.E8 q, hv⟩ :=
    hKc.trans (LieTypeIndex.fieldOrder_E8 q).symm
  have hK5 : 5 ≤ Nat.card K := by rw [hcard]; omega
  have c0 : CenClosed.{0} (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩) :=
    CenClosed.of_mulEquiv f.symm (fun E _ _ π hπ hk =>
      CFSG.LieType.Steinberg.CentralExt.AdjointClosed.e8_exists_section_of_central hK5 hπ hk)
  have cu : CenClosed.{u} (ValidLieTypeIndex.Group ⟨.E8 q, hv⟩) :=
    CenClosed.of_mulEquiv f.symm (fun E _ _ π hπ hk =>
      CFSG.LieType.Steinberg.CentralExt.AdjointClosed.e8_exists_section_of_central hK5 hπ hk)
  exact qsr_autCover_of_simple_closed hnab.2.2 c0 cu hE hS e

end NikolovSegal.Quasisimple.LargeField.QSRest
