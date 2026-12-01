module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.Prime
public import LeanEval.Ore.Sporadic.Local.Cyclic

/-!
# Order 33: generic lemmas

* `mem_commutatorSet_of_conj_pow`: if `b g b⁻¹ = g ^ κ` with `κ - 1` coprime to `ord g`, `g` is a commutator.
* `exists_normalizer_nontriv`: in a group with `|M| = 2694384000`, an element `σ` of order 11 with
  `|C_M(σ)| = 33` is normalised by an element acting as a non-trivial power.
-/

public section

namespace CFSG.LeanEval.Ore.LyR3.W33

open Subgroup

theorem mem_commutatorSet_of_conj_pow {G : Type*} [Group G] {g b : G} {κ : ℕ}
    (hn : 1 < orderOf g) (hκ : Nat.Coprime (κ - 1) (orderOf g)) (hκ1 : 1 ≤ κ)
    (h : b * g * b⁻¹ = g ^ κ) : g ∈ commutatorSet G := by
  obtain ⟨e, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime hκ hn
  refine ⟨b, g ^ e, ?_⟩
  rw [commutatorElement_def, show b * g ^ e * b⁻¹ * (g ^ e)⁻¹ =
    (b * g * b⁻¹) ^ e * (g ^ e)⁻¹ by rw [conj_pow], h, ← pow_mul]
  have h1 : g ^ (κ * e) * (g ^ e)⁻¹ = g ^ ((κ - 1) * e) := by
    have : κ * e = (κ - 1) * e + e := by
      obtain ⟨c, rfl⟩ : ∃ c, κ = c + 1 := ⟨κ - 1, by omega⟩
      simp [Nat.add_mul]
    rw [this, pow_add]; group
  rw [h1, ← pow_mod_orderOf, he.2, pow_one]

theorem exists_normalizer_nontriv {M : Type*} [Group M] [Finite M] {σ : M} (hσ : orderOf σ = 11)
    (hnd : ¬ 11 ^ 2 ∣ Nat.card M) (hC : Nat.card (centralizer ({σ} : Set M)) = 33)
    (hM : Nat.card M = 2694384000) :
    ∃ n : M, ∃ k : ℕ, n * σ * n⁻¹ = σ ^ k ∧ k % 11 ≠ 1 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  by_contra H
  push_neg at H
  obtain ⟨P, hP⟩ := Cyclic.exists_sylow_eq_zpowers hσ hnd
  have hN : normalizer ((P : Subgroup M) : Set M) = centralizer ({σ} : Set M) := by
    apply le_antisymm
    · intro n hn
      rw [mem_centralizer_singleton_iff]
      have hmem : n * σ * n⁻¹ ∈ (P : Subgroup M) := by
        have hσP : σ ∈ (P : Subgroup M) := by rw [hP]; exact mem_zpowers σ
        exact (Subgroup.mem_normalizer_iff.1 hn σ).1 hσP
      rw [hP] at hmem
      obtain ⟨j, hj⟩ := mem_zpowers_iff.1 hmem
      have hk : n * σ * n⁻¹ = σ ^ (j % 11).toNat := by
        have h0 : 0 ≤ j % (11 : ℤ) := Int.emod_nonneg _ (by norm_num)
        have hz := zpow_mod_orderOf σ j
        rw [hσ] at hz
        push_cast at hz
        rw [← zpow_natCast, Int.toNat_of_nonneg h0, hz, hj]
      have h1 := H n _ hk
      have h2 : σ ^ (j % 11).toNat = σ := by
        rw [← pow_mod_orderOf, hσ, h1, pow_one]
      rw [h2] at hk
      exact mul_inv_eq_iff_eq_mul.1 hk
    · rw [hP, ← Cyclic.centralizer_zpowers_eq σ]
      first
        | exact Subgroup.centralizer_le_normalizer (H := zpowers σ)
        | exact Subgroup.centralizer_le_normalizer (s := (zpowers σ : Set M))
        | exact Subgroup.centralizer_le_normalizer
  have h1 := card_sylow_modEq_one 11 M
  rw [Sylow.card_eq_index_normalizer P] at h1
  change (normalizer ((P : Subgroup M) : Set M)).index ≡ 1 [MOD 11] at h1
  rw [hN] at h1
  have h2 := Subgroup.card_mul_index (centralizer ({σ} : Set M))
  rw [hC, hM] at h2
  have h3 : (centralizer ({σ} : Set M)).index = 81648000 := by omega
  rw [h3] at h1
  revert h1
  decide

theorem exists_conj_pow_of_centralizer {G : Type*} [Group G] {z s : G}
    (hs : s * z * s⁻¹ = z⁻¹) (x : G) (hx : x * z = z * x) : x * z⁻¹ * x⁻¹ = z⁻¹ := by
  have : x * z * x⁻¹ = z := by rw [hx]; group
  calc x * z⁻¹ * x⁻¹ = (x * z * x⁻¹)⁻¹ := by group
    _ = z⁻¹ := by rw [this]

end CFSG.LeanEval.Ore.LyR3.W33
