module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Accept
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QMN

/-! # Definitions for the reduction to acceptable subgroups (NS12 Prop `accept`)

For finite `G` and `H ⊴ G`: `H₁ = [H,_n G]` (`n = |G|`, the stable term), `G_s` the soluble
residual (stable term of the derived series), `H₂ = [H₁,G_s]`, `D = H₂ ⊓ ⋂ {M ⊴ G : H₂/M a bad
chief factor}`, `H₃ = [D,G_s]`. -/

@[expose] public section

namespace NikolovSegal.RelComm.AcceptSeries

universe u

open KeyThm

variable {G : Type u} [Group G]

/-- the soluble residual (stable term of the derived series) -/
noncomputable def solRes (G : Type u) [Group G] : Subgroup G := derivedSeries G (Nat.card G)

/-- `H₁ = [H,_n G]`, `n = |G|` (the stable term of the lower central iteration). -/
noncomputable def H1 (H : Subgroup G) : Subgroup G := cIter (Nat.card G) H

/-- `H₂ = [H₁, G_s]`. -/
noncomputable def H2 (H : Subgroup G) : Subgroup G := ⁅H1 H, solRes G⁆

/-- normal subgroups `M < B` with `B/M` a bad chief factor of `G`
(non-abelian, fewer than three components). -/
noncomputable def IsBadBelow (B M : Subgroup G) : Prop :=
  M.Normal ∧ M < B ∧ (∀ M' : Subgroup G, M'.Normal → M ≤ M' → M' ≤ B → M' = M ∨ M' = B) ∧
    ¬ ⁅B, B⁆ ≤ M ∧ Nat.card {N : Subgroup G // QSS.Comp.IsMinS B M N} < 3

/-- `D = H₂ ⊓ ⋂ {M : H₂/M bad chief factor}`. -/
noncomputable def Dsub (H : Subgroup G) : Subgroup G :=
  H2 H ⊓ ⨅ (M : Subgroup G) (_ : IsBadBelow (H2 H) M), M

/-- `H₃ = [D, G_s]`. -/
noncomputable def H3 (H : Subgroup G) : Subgroup G := ⁅Dsub H, solRes G⁆

instance solRes_normal : (solRes G).Normal := by unfold solRes; infer_instance

instance H1_normal (H : Subgroup G) [H.Normal] : (H1 H).Normal := cIter_normal _ _

instance H2_normal (H : Subgroup G) [H.Normal] : (H2 H).Normal :=
  Subgroup.commutator_normal _ _

instance Dsub_normal (H : Subgroup G) [H.Normal] : (Dsub H).Normal := by
  haveI : (⨅ (M : Subgroup G) (_ : IsBadBelow (H2 H) M), M).Normal := by
    refine ⟨fun n hn g => ?_⟩
    simp only [Subgroup.mem_iInf] at hn ⊢
    intro M hM
    exact (hM.1).conj_mem n (hn M hM) g
  unfold Dsub; infer_instance

instance H3_normal (H : Subgroup G) [H.Normal] : (H3 H).Normal :=
  Subgroup.commutator_normal _ _

theorem H3_le_H2 (H : Subgroup G) [H.Normal] : H3 H ≤ H2 H :=
  (Subgroup.commutator_mono inf_le_left le_rfl).trans (Subgroup.commutator_le_left _ _)

theorem H2_le_H1 (H : Subgroup G) [H.Normal] : H2 H ≤ H1 H :=
  Subgroup.commutator_le_left _ _

end NikolovSegal.RelComm.AcceptSeries
