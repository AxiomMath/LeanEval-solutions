module

public import LeanEval.Ore.Lie.F4.AdjointRegular

/-!
# The F4 data for the regular torus element
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley

/-- Coefficients of `ρ^∨` in terms of simple coroots. -/
@[expose] def f4c : Fin Tag.F4.rank → ℤ := ![11, 21, 15, 8]

theorem f4_cartan_col : ∀ j, ∑ i, f4c i * Tag.F4.cartan i j = 1 := by
  intro j
  revert j
  decide +kernel

theorem f4_heightBound : HeightBound Tag.F4 11 := by
  refine ⟨by norm_num, fun α hα => ?_⟩
  have h : α ∈ rootFinset Tag.F4 := mem_rootFinset.2 hα
  have key : ∀ α ∈ rootFinset Tag.F4, |height (τ := Tag.F4) α| ≤ 11 := by decide +kernel
  exact key α h

/-- A unit of a finite field of size at least `k+2` whose first `k` positive powers differ from 1. -/
theorem exists_regular_unit (K : Type) [Field K] [Finite K] (n : ℕ) (hK : n + 1 ≤ Nat.card K - 1) :
    ∃ s : Kˣ, ∀ k : ℕ, 1 ≤ k → k ≤ n → s ^ k ≠ 1 := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = Nat.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card]
  refine ⟨g, fun k hk1 hkn h => ?_⟩
  have := orderOf_le_of_pow_eq_one (by omega) h
  omega

/-- The F4 regular torus data, over a finite field with at least 24 elements. -/
theorem f4_regular_data (K : Type) [Field K] [Finite K] (hK : 24 ≤ Nat.card K) :
    ∃ s : Kˣ, (∀ x ∈ adjU Tag.F4 K, regH Tag.F4 K f4c s * x * (regH Tag.F4 K f4c s)⁻¹ ∈ adjU Tag.F4 K) ∧
      (∀ x ∈ adjU Tag.F4 K, regH Tag.F4 K f4c s * x = x * regH Tag.F4 K f4c s → x = 1) ∧
      (∀ x ∈ adjV Tag.F4 K, regH Tag.F4 K f4c s * x * (regH Tag.F4 K f4c s)⁻¹ ∈ adjV Tag.F4 K) ∧
      (∀ x ∈ adjV Tag.F4 K, regH Tag.F4 K f4c s * x = x * regH Tag.F4 K f4c s → x = 1) := by
  obtain ⟨s, hs⟩ := exists_regular_unit K 22 (by omega)
  have hs' : ∀ k : ℕ, 1 ≤ k → (k : ℤ) ≤ 2 * 11 * 1 → s ^ k ≠ 1 := fun k h1 h2 =>
    hs k h1 (by omega)
  exact ⟨s, fun x hx => regH_norm_U _ _ hx, fun x hx hc => regH_cent_U f4_heightBound f4c 1 one_pos
    f4_cartan_col s hs' hx hc, fun x hx => regH_norm_V _ _ hx,
    fun x hx hc => regH_cent_V f4_heightBound f4c 1 one_pos f4_cartan_col s hs' hx hc⟩

end CFSG.LeanEval.Ore.Chev
