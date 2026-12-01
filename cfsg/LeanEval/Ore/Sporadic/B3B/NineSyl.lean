module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Sylow plumbing for the 9-layer: an element of `p`-power order is conjugate into any subgroup of full `p`-power order
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Pointwise

theorem conj_into_sylow {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Subgroup G)
    (hP : Nat.card P = p ^ (Nat.card G).factorization p) (x : G) (hx : ∃ n, orderOf x = p ^ n) :
    ∃ g : G, g * x * g⁻¹ ∈ P := by
  have hx' : IsPGroup p (Subgroup.zpowers x) := by
    obtain ⟨n, hn⟩ := hx
    exact IsPGroup.of_card (by rw [Nat.card_zpowers, hn])
  obtain ⟨R, hR⟩ := hx'.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G R (Sylow.ofCard P hP)
  refine ⟨g, ?_⟩
  have h1 : ((g • R : Sylow p G) : Subgroup G) = P := by
    have := congrArg (fun Q : Sylow p G => (Q : Subgroup G)) hg
    simpa [Sylow.ofCard] using this
  have h2 : x ∈ (R : Subgroup G) := hR (Subgroup.mem_zpowers x)
  rw [← h1, Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists]
  exact ⟨x, h2, by simp [MulAut.conj_apply]⟩

theorem conj_into_sylow_sub {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (C P : Subgroup G)
    (hPC : P ≤ C) (hP : Nat.card P = p ^ (Nat.card C).factorization p) (x : G) (hxC : x ∈ C)
    (hx : ∃ n, orderOf x = p ^ n) : ∃ g ∈ C, g * x * g⁻¹ ∈ P := by
  have hc : Nat.card (P.subgroupOf C) = p ^ (Nat.card C).factorization p := by
    rw [← hP]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv
  obtain ⟨g, hg⟩ := conj_into_sylow p (P.subgroupOf C) hc ⟨x, hxC⟩ (by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by rw [Subgroup.orderOf_mk]; exact hn⟩)
  refine ⟨g, g.2, ?_⟩
  have := hg
  rw [Subgroup.mem_subgroupOf] at this
  simpa using this

end CFSG.LeanEval.Ore.B3B
