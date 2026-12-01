module

public import LeanEval.Ore.Sporadic.J4.P.GenSylow
public import LeanEval.Ore.Sporadic.Criteria
public import Mathlib.Tactic.NormNum.Prime

/-!
# Generic `p = 5`: Sylow conjugation, the decomposition `g = t^a h`, and `t^a ~ t`
-/

public section

namespace CFSG.LeanEval.Ore.J4P5

open Subgroup CFSG.LeanEval.Ore CFSG.LeanEval.Ore.J4P

variable {G : Type*} [Group G] [Finite G]

theorem sylow_conj_gen {C R : Subgroup G} {p k : ℕ} [hp : Fact p.Prime] (hRC : R ≤ C)
    (hR : Nat.card R = p ^ k) (hfac : (Nat.card C).factorization p = k) {h : G} (hh : h ∈ C)
    (hpk : h ^ (p ^ k) = 1) : ∃ x ∈ C, x * h * x⁻¹ ∈ R := by
  have hQ : Nat.card (R.subgroupOf C) = p ^ (Nat.card C).factorization p := by
    rw [hfac, ← hR]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRC).toEquiv
  have hS : IsPGroup p (zpowers (⟨h, hh⟩ : C)) := by
    have hd : orderOf (⟨h, hh⟩ : C) ∣ p ^ k := by
      rw [Subgroup.orderOf_mk]; exact orderOf_dvd_of_pow_eq_one hpk
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 hd
    exact IsPGroup.of_card (n := j) (by rw [Nat.card_zpowers, hj])
  obtain ⟨c, hc⟩ := exists_conj_sylow (R.subgroupOf C) hQ hS
  refine ⟨(c : G), c.2, ?_⟩
  have := hc ⟨h, hh⟩ (mem_zpowers _)
  exact (Subgroup.mem_subgroupOf).1 this

theorem decomp5 {t g : G} (ht : orderOf t = 5) (htg : t ∈ zpowers g) (hN : orderOf g ∣ 2240) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 4 ∧ ∃ h : G, h ^ 448 = 1 ∧ h * t = t * h ∧ g = t ^ a * h := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  set N := orderOf g with hNdef
  have h5N : 5 ∣ N := ht ▸ orderOf_dvd_of_mem_zpowers htg
  have hg : g ^ 2240 = 1 := orderOf_dvd_iff_pow_eq_one.1 hN
  set x := g ^ 896 with hx
  set h := g ^ 1345 with hh
  have hgx : g = x * h := by
    rw [hx, hh, ← pow_add, show 896 + 1345 = 2240 + 1 by norm_num, pow_succ, hg, one_mul]
  have hx5 : x ^ 5 = 1 := by
    rw [hx, ← pow_mul, show 896 * 5 = 2240 * 2 by norm_num, pow_mul, hg, one_pow]
  have hx1 : x ≠ 1 := by
    intro h1
    have : N ∣ 896 := orderOf_dvd_of_pow_eq_one h1
    have := h5N.trans this
    omega
  have hxo : orderOf x = 5 := orderOf_eq_prime hx5 hx1
  have h448 : h ^ 448 = 1 := by
    rw [hh, ← pow_mul, show 1345 * 448 = 2240 * 269 by norm_num, pow_mul, hg, one_pow]
  obtain ⟨e, he⟩ := mem_zpowers_iff.1 htg
  have hcomm : h * t = t * h := by
    rw [← he, hh]
    exact (((Commute.refl g).zpow_right e).pow_left 1345).eq
  have hxA : x ∈ zpowers g := ⟨896, by simp [hx]⟩
  have hxt : x ∈ zpowers t := by
    set A := zpowers g with hA
    have hxle : zpowers x ≤ A := (zpowers_le).2 hxA
    have htle : zpowers t ≤ A := (zpowers_le).2 htg
    have hc1 : Nat.card ((zpowers x).subgroupOf A) = 5 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hxle).toEquiv, Nat.card_zpowers, hxo]
    have hc2 : Nat.card ((zpowers t).subgroupOf A) = 5 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe htle).toEquiv, Nat.card_zpowers, ht]
    have heq : (zpowers x).subgroupOf A = (zpowers t).subgroupOf A :=
      (IsCyclic.subgroup_eq_iff_card_eq).2 (hc1.trans hc2.symm)
    have : (⟨x, hxA⟩ : A) ∈ (zpowers x).subgroupOf A := mem_zpowers x
    rw [heq] at this
    exact this
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hxt
  have hkmod : t ^ (k % 5) = x := by
    have := zpow_mod_orderOf t k
    rw [ht] at this
    rw [← hk]; exact_mod_cast this
  have hk0 : k % 5 ≠ 0 := by
    intro h0
    rw [h0, zpow_zero] at hkmod
    exact hx1 hkmod.symm
  have hk5 : k % 5 < 5 := Int.emod_lt_of_pos _ (by norm_num)
  have hknn : 0 ≤ k % 5 := Int.emod_nonneg _ (by norm_num)
  refine ⟨(k % 5).toNat, by omega, by omega, h, h448, hcomm, ?_⟩
  rw [hgx]
  congr 1
  rw [← zpow_natCast, Int.toNat_of_nonneg hknn, hkmod]

theorem conj_pow_t {n t : G} (hn : n⁻¹ * t * n = t ^ 2) (k : ℕ) :
    ∀ j : ℕ, (n ^ j)⁻¹ * t ^ k * n ^ j = t ^ (2 ^ j * k)
  | 0 => by simp
  | j + 1 => by
    have ih := conj_pow_t hn k j
    have e : (n ^ (j + 1))⁻¹ * t ^ k * n ^ (j + 1)
        = n⁻¹ * ((n ^ j)⁻¹ * t ^ k * n ^ j) * n := by
      rw [pow_succ]; group
    rw [e, ih]
    have : n⁻¹ * t ^ (2 ^ j * k) * n = (n⁻¹ * t * n) ^ (2 ^ j * k) := by
      have h0 : (n⁻¹ * t * (n⁻¹)⁻¹) ^ (2 ^ j * k) = n⁻¹ * t ^ (2 ^ j * k) * (n⁻¹)⁻¹ := conj_pow
      simpa using h0.symm
    rw [this, hn, ← pow_mul, show 2 ^ (j + 1) * k = 2 * (2 ^ j * k) by ring]

theorem reduce_a1 {n t : G} (ht5 : t ^ 5 = 1) (hn : n⁻¹ * t * n = t ^ 2) {a : ℕ} (ha : 1 ≤ a)
    (ha4 : a ≤ 4) : ∃ c : G, c⁻¹ * t ^ a * c = t := by
  have key : ∀ m : ℕ, m % 5 = 1 → t ^ m = t := fun m hm => by
    rw [← Nat.div_add_mod m 5, hm, pow_add, pow_mul, ht5, one_pow, one_mul, pow_one]
  interval_cases a
  · exact ⟨1, by simp⟩
  · refine ⟨n ^ 3, ?_⟩
    rw [conj_pow_t hn 2 3]; exact key _ (by norm_num)
  · refine ⟨n ^ 1, ?_⟩
    rw [conj_pow_t hn 3 1]; exact key _ (by norm_num)
  · refine ⟨n ^ 2, ?_⟩
    rw [conj_pow_t hn 4 2]; exact key _ (by norm_num)

end CFSG.LeanEval.Ore.J4P5
