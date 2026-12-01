module

public import LeanEval.Ore.Sporadic.J4.P.Gen7A
public import LeanEval.Ore.Sporadic.J4.P.GenSylow
public import Mathlib.Tactic.NormNum.Prime

/-!
# Generic `p = 7`: Sylow conjugation and the decomposition `g = t^a h`
-/

public section

namespace CFSG.LeanEval.Ore.J4P

open Subgroup CFSG.LeanEval.Ore

variable {G : Type*} [Group G] [Finite G]

theorem sylow_conj_in {C R : Subgroup G} (hRC : R ≤ C) (hR : Nat.card R = 2 ^ 3)
    (hC : Nat.card C = 840) {h : G} (hh : h ∈ C) (h8 : h ^ 8 = 1) :
    ∃ x ∈ C, x * h * x⁻¹ ∈ R := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac : (Nat.card C).factorization 2 = 3 := by
    rw [hC, Nat.factorization_def _ Nat.prime_two]
    have : padicValNat 2 840 = 3 := by decide +kernel
    exact this
  have hQ : Nat.card (R.subgroupOf C) = 2 ^ (Nat.card C).factorization 2 := by
    rw [hfac, ← hR]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRC).toEquiv
  have hS : IsPGroup 2 (zpowers (⟨h, hh⟩ : C)) := by
    have hd : orderOf (⟨h, hh⟩ : C) ∣ 2 ^ 3 := by
      have : orderOf (⟨h, hh⟩ : C) ∣ 8 := by
        rw [Subgroup.orderOf_mk]; exact orderOf_dvd_of_pow_eq_one h8
      simpa using this
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    exact IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])
  obtain ⟨c, hc⟩ := exists_conj_sylow (R.subgroupOf C) hQ hS
  refine ⟨(c : G), c.2, ?_⟩
  have := hc ⟨h, hh⟩ (mem_zpowers _)
  exact (Subgroup.mem_subgroupOf).1 this

theorem decomp7 {t g : G} (ht : orderOf t = 7) (htg : t ∈ zpowers g)
    (hN : orderOf g = 7 ∨ orderOf g = 14 ∨ orderOf g = 28 ∨ orderOf g = 56) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 6 ∧ ∃ h : G, h ^ 8 = 1 ∧ h * t = t * h ∧ g = t ^ a * h := by
  set N := orderOf g with hNdef
  have hN7 : 7 ∣ N := by rcases hN with h | h | h | h <;> rw [h] <;> norm_num
  have hN56 : N ∣ 56 := by rcases hN with h | h | h | h <;> rw [h] <;> norm_num
  have hN7le : 7 ≤ N := Nat.le_of_dvd (orderOf_pos g) hN7
  have hg : g ^ N = 1 := pow_orderOf_eq_one g
  set x := g ^ 8 with hx
  set h := g ^ (N - 7) with hh
  have hgx : g = x * h := by
    rw [hx, hh, ← pow_add]
    have : 8 + (N - 7) = N + 1 := by omega
    rw [this, pow_succ, hg, one_mul]
  have hx7 : x ^ 7 = 1 := by
    rw [hx, ← pow_mul]
    have h56 : N ∣ 8 * 7 := by simpa using hN56
    exact orderOf_dvd_iff_pow_eq_one.1 h56
  have hx1 : x ≠ 1 := by
    intro h1
    have : N ∣ 8 := orderOf_dvd_of_pow_eq_one h1
    have := Nat.le_of_dvd (by norm_num) this
    have h78 : 7 ∣ 8 := hN7.trans ‹N ∣ 8›
    omega
  have hxo : orderOf x = 7 := by
    haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact orderOf_eq_prime hx7 hx1
  have h8 : h ^ 8 = 1 := by
    rw [hh, ← pow_mul]
    refine orderOf_dvd_iff_pow_eq_one.1 ?_
    have h1 : N ∣ (N - 7) * 8 := by
      have : (N - 7) * 8 = N * 8 - 56 := by omega
      rw [this]
      exact Nat.dvd_sub (Dvd.dvd.mul_right (dvd_refl N) 8) hN56
    exact h1
  -- `h` commutes with `t`
  obtain ⟨e, he⟩ := mem_zpowers_iff.1 htg
  have hcomm : h * t = t * h := by
    rw [← he, hh]
    exact (((Commute.refl g).zpow_right e).pow_left (N - 7)).eq
  -- `x ∈ ⟨t⟩`: both are subgroups of order 7 of the cyclic group `⟨g⟩`
  have hxA : x ∈ zpowers g := ⟨8, by simp [hx]⟩
  have hxt : x ∈ zpowers t := by
    set A := zpowers g with hA
    have hxle : zpowers x ≤ A := (zpowers_le).2 hxA
    have htle : zpowers t ≤ A := (zpowers_le).2 htg
    have hc1 : Nat.card ((zpowers x).subgroupOf A) = 7 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hxle).toEquiv, Nat.card_zpowers, hxo]
    have hc2 : Nat.card ((zpowers t).subgroupOf A) = 7 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe htle).toEquiv, Nat.card_zpowers, ht]
    have heq : (zpowers x).subgroupOf A = (zpowers t).subgroupOf A :=
      (IsCyclic.subgroup_eq_iff_card_eq).2 (hc1.trans hc2.symm)
    have : (⟨x, hxA⟩ : A) ∈ (zpowers x).subgroupOf A := mem_zpowers x
    rw [heq] at this
    exact this
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hxt
  have hkmod : t ^ (k % 7) = x := by
    have := zpow_mod_orderOf t k
    rw [ht] at this
    rw [← hk]; exact_mod_cast this
  have hk0 : k % 7 ≠ 0 := by
    intro h0
    rw [h0, zpow_zero] at hkmod
    exact hx1 hkmod.symm
  have hk7 : k % 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
  have hknn : 0 ≤ k % 7 := Int.emod_nonneg _ (by norm_num)
  refine ⟨(k % 7).toNat, by omega, by omega, h, h8, hcomm, ?_⟩
  rw [hgx]
  congr 1
  rw [← zpow_natCast, Int.toNat_of_nonneg hknn, hkmod]

end CFSG.LeanEval.Ore.J4P
