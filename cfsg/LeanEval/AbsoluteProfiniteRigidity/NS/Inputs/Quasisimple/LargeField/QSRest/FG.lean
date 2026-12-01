module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.FG.Main
public import CFSG.LieType.Steinberg.CentralExt.G2Multiplier

/-!
# Leaf `FG`: `F₄(q)` and `G₂(q)`

Both are centrally closed for `q ≥ 5` (`f4/g2_exists_section_of_central`), so a perfect `S` with
`S/Z(S) ≃* d.Group` is `d.Group` itself and `lie_autCover_FG` applies.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

open TauCeti CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree

universe u

theorem qsr_fg_section {t : ReeTag} {K : Type} [Field K] [Finite K] (hK5 : 5 ≤ Nat.card K)
    {E : Type*} [Group E] {π : E →* adjointGroup t.tag K} (hπ : Function.Surjective π)
    (hk : π.ker ≤ Subgroup.center E) : ∃ s : adjointGroup t.tag K →* E, ∀ g, π (s g) = g := by
  cases t
  · exact CFSG.LieType.Steinberg.CentralExt.AdjointClosed.g2_exists_section_of_central hK5 hπ hk
  · exact CFSG.LieType.Steinberg.CentralExt.AdjointClosed.f4_exists_section_of_central hK5 hπ hk

theorem qsr_leaf_FG : QSRGoal.{u} (fun d => (∃ q, d.1 = .F4 q) ∨ (∃ q, d.1 = .G2 q)) := by
  obtain ⟨K₀, M, h⟩ := FG.lie_autCover_FG
  refine ⟨max K₀ 4, M, fun d hd hK S _ _ hS e => ?_⟩
  have hE := h d hd (lt_of_le_of_lt (le_max_left _ _) hK)
  have hnab := lie_isNonabSimple d
  haveI := hnab.1
  haveI := hnab.2.1
  obtain ⟨t, K, _, _, hcard, ⟨f⟩⟩ := FG.fg_bridge d hd
  have hK5 : 5 ≤ Nat.card K := by rw [hcard]; omega
  have c0 : CenClosed.{0} d.Group :=
    CenClosed.of_mulEquiv f.symm (fun E _ _ π hπ hk => qsr_fg_section hK5 hπ hk)
  have cu : CenClosed.{u} d.Group :=
    CenClosed.of_mulEquiv f.symm (fun E _ _ π hπ hk => qsr_fg_section hK5 hπ hk)
  exact qsr_autCover_of_simple_closed hnab.2.2 c0 cu hE hS e

end NikolovSegal.Quasisimple.LargeField.QSRest
