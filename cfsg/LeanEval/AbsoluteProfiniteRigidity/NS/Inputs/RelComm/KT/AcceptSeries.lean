module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Accept
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.Stable
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.Mid
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.Narrow
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.Last

/-! # Reduction of ABS to acceptable normal subgroups (NS12 Prop `accept`, `H ≤ G₀` form)

For `G = ⟨g₁,…,g_r⟩` finite and `H ⊴ G`, `H ≤ G₀`: there are normal `H₃ ≤ H₂ ≤ H₁ ≤ [H,G]` with
1. `[H,G] = ∏ᵢ [H,gᵢ] · H₁` (`H₁ = [H,_ω G]`, NS12 Lemma `basiccomm`);
2. `H₁/H₂` acceptable in `G/H₂` (`H₂ = [H₁, G_s]`, `G_s` the soluble residual: `H₁/H₂` soluble);
3. `H₂ = (∏ᵢ [H,gᵢ][H,gᵢ⁻¹])^{*c} · H₃` (the narrow part `H₂/H₃`; NS12 Lemmas L1, L3, L4: since
   `H ≤ G₀` there are no simple chief factors in `H` (`G0.not_simple_of_le_finG0`), so only `S × S`
   factors swapped by some `gᵢ` occur — `FourFactors.comm_mem_twistSet_four` and the commutator
   width `δ*` of quasisimple groups `hδ`);
4. `H₃` acceptable in `G` (`H₃ = [D, G_s]`; Schreier `hO`).
Commutators: `[a,y] = a⁻¹y⁻¹ay`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm AcceptSeries

theorem exists_accept_series (hO : NikolovSegal.OutDerivedBound.{u})
    (hδ : KeyThm.QuasisimpleCommWidth.{u}) (r : ℕ) :
    ∃ c : ℕ, ∀ (G : Type u) [Group G] [Finite G] (g : Fin r → G),
      Subgroup.closure (Set.range g) = ⊤ → ∀ (H : Subgroup G) [H.Normal], H ≤ finG0 G →
      ∃ H₁ H₂ H₃ : Subgroup G, ∃ hH₂ : H₂.Normal, H₁.Normal ∧ H₃.Normal ∧ H₃ ≤ H₂ ∧ H₂ ≤ H₁ ∧
        H₁ ≤ ⁅H, (⊤ : Subgroup G)⁆ ∧
        (∀ x ∈ ⁅H, (⊤ : Subgroup G)⁆, ∃ (a : Fin r → H) (y : G), y ∈ H₁ ∧
          x = (prodFin fun i => ((a i : G))⁻¹ * (g i)⁻¹ * (a i : G) * g i) * y) ∧
        Acceptable (H₁.map (@QuotientGroup.mk' G _ H₂ hH₂)) ∧
        (∀ x ∈ H₂, ∃ (a b : Fin c → Fin r → H) (y : G), y ∈ H₃ ∧
          x = (prodFin fun k => prodFin fun i =>
            ((a k i : G))⁻¹ * (g i)⁻¹ * (a k i : G) * g i *
              (((b k i : G))⁻¹ * g i * (b k i : G) * (g i)⁻¹)) * y) ∧
        Acceptable H₃ := by
  obtain ⟨c, hc⟩ := narrow_part hO hδ r
  refine ⟨c, fun G _ _ g hg H _ hH => ?_⟩
  have hn : 0 < Nat.card G := Nat.card_pos
  obtain ⟨k, hk⟩ : ∃ k, Nat.card G = k + 1 := ⟨Nat.card G - 1, by omega⟩
  refine ⟨H1 H, H2 H, H3 H, inferInstance, inferInstance, inferInstance, H3_le_H2 H, H2_le_H1 H,
    ?_, ?_, acceptable_H1_map H, hc G g hg H hH, acceptable_H3 hO H⟩
  · unfold H1
    rw [hk, cIter_succ']
    exact Subgroup.commutator_mono (cIter_le k H) le_rfl
  · intro x hx
    obtain ⟨a, w, hw, hx'⟩ := nilpComm g hg H (Nat.card G) x hx
    refine ⟨a, w, ?_, hx'⟩
    have : w ∈ cIter (Nat.card G + 1) H := hw
    rwa [cIter_succ', show cIter (Nat.card G) H = H1 H from rfl, cIter_card_stable H] at this

end NikolovSegal.RelComm
