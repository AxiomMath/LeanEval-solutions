module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# P7: decomposing `g` with `t ∈ ⟨g⟩` and `o(g) = 2^e · 7`

If `o(t) = 7`, `t ∈ ⟨g⟩` and `o(g) = 2^e · 7` with `e ≥ 1`, then `g = t^a · s` with `s ∈ ⟨g⟩`
a nontrivial 2-element and `a` a natural number.
-/

public section

namespace CFSG.LeanEval.Ore.P7

open Subgroup

variable {G : Type*} [Group G]

theorem decomp_two_seven (t g : G) (ht : orderOf t = 7) (htg : t ∈ zpowers g) {e : ℕ}
    (he : 1 ≤ e) (hg : orderOf g = 2 ^ e * 7) :
    ∃ (a : ℕ) (s : G), s ∈ zpowers g ∧ s ≠ 1 ∧ (∃ k : ℕ, orderOf s = 2 ^ k) ∧ g = t ^ a * s := by
  classical
  have hcop : IsCoprime (7 : ℤ) ((2 : ℤ) ^ e) := by
    have : Nat.Coprime 7 (2 ^ e) := Nat.Coprime.pow_right e (by decide)
    exact_mod_cast (Nat.isCoprime_iff_coprime.mpr this)
  obtain ⟨x, y, hxy⟩ := hcop
  have hgN : g ^ (2 ^ e * 7) = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hgNz : ∀ m : ℤ, g ^ (((2 ^ e * 7 : ℕ) : ℤ) * m) = 1 := by
    intro m; rw [zpow_mul, zpow_natCast, hgN, one_zpow]
  have ht7 : t ^ 7 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  -- primary decomposition
  have hg1 : g = g ^ (x * 7) * g ^ (y * 2 ^ e) := by
    rw [← zpow_add, hxy, zpow_one]
  have hcomm : Commute (g ^ (x * 7)) (g ^ (y * 2 ^ e)) := (Commute.refl g).zpow_zpow _ _
  have hs2 : (g ^ (x * 7)) ^ (2 ^ e) = 1 := by
    rw [← zpow_natCast, ← zpow_mul]
    have : x * 7 * ((2 ^ e : ℕ) : ℤ) = ((2 ^ e * 7 : ℕ) : ℤ) * x := by push_cast; ring
    rw [this]; exact hgNz x
  have ht'7 : (g ^ (y * 2 ^ e)) ^ 7 = 1 := by
    rw [← zpow_natCast, ← zpow_mul]
    have : y * 2 ^ e * ((7 : ℕ) : ℤ) = ((2 ^ e * 7 : ℕ) : ℤ) * y := by push_cast; ring
    rw [this]; exact hgNz y
  obtain ⟨k2, -, hord2⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hs2)
  -- `t = g ^ k`
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp htg
  have hdiv : ((2 ^ e * 7 : ℕ) : ℤ) ∣ k * 7 := by
    have h1 : g ^ (k * 7) = 1 := by
      have : t ^ ((7 : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; exact ht7
      rw [zpow_mul, hk]
      rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) from rfl, zpow_natCast]; exact ht7
    have := orderOf_dvd_iff_zpow_eq_one.mpr h1
    rw [hg] at this; exact_mod_cast this
  obtain ⟨k', hk'⟩ : (2 : ℤ) ^ e ∣ k := by
    have : (2 : ℤ) ^ e * 7 ∣ k * 7 := by exact_mod_cast hdiv
    exact Int.dvd_of_mul_dvd_mul_right (by norm_num) this
  have h7k' : ¬ (7 : ℤ) ∣ k' := by
    rintro ⟨m, rfl⟩
    have h1 : t = 1 := by
      rw [← hk, hk']
      have : (2 : ℤ) ^ e * (7 * m) = ((2 ^ e * 7 : ℕ) : ℤ) * m := by push_cast; ring
      rw [this]; exact hgNz m
    rw [h1, orderOf_one] at ht; omega
  have hcop' : IsCoprime (7 : ℤ) k' := by
    have h1 : Nat.Coprime 7 k'.natAbs := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (fun h =>
      h7k' (Int.natCast_dvd.mpr h))
    exact Int.isCoprime_iff_gcd_eq_one.mpr h1
  obtain ⟨v, u, hvu⟩ := hcop'
  -- `g ^ (y * 2^e) = t ^ (y * u)`
  have hta : g ^ (y * 2 ^ e) = t ^ (y * u) := by
    rw [← hk, ← zpow_mul, hk']
    have h2 : (2 : ℤ) ^ e * k' * (y * u) - y * 2 ^ e = - (((2 ^ e * 7 : ℕ) : ℤ) * (y * v)) := by
      push_cast; linear_combination (y * 2 ^ e) * hvu
    have h3 : g ^ ((2 : ℤ) ^ e * k' * (y * u)) = g ^ (y * 2 ^ e) := by
      have : g ^ ((2 : ℤ) ^ e * k' * (y * u) - y * 2 ^ e) = 1 := by
        rw [h2, zpow_neg, hgNz, inv_one]
      rw [zpow_sub, mul_inv_eq_one] at this
      exact this
    exact h3.symm
  -- convert the exponent to a natural number
  have e1 : t ^ (y * u) = t ^ ((y * u) % ((7 : ℕ) : ℤ)) := zpow_eq_zpow_emod' (y * u) ht7
  have e2 : (((y * u) % 7).toNat : ℤ) = (y * u) % ((7 : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hta' : g ^ (y * 2 ^ e) = t ^ ((y * u) % 7).toNat := by
    rw [hta, e1, ← e2, zpow_natCast]
  refine ⟨((y * u) % 7).toNat, g ^ (x * 7), mem_zpowers_iff.mpr ⟨x * 7, rfl⟩, ?_, ⟨k2, hord2⟩, ?_⟩
  · intro hs1
    rw [hs1, one_mul] at hg1
    have h7 : g ^ 7 = (g ^ (y * 2 ^ e)) ^ 7 := congrArg (· ^ 7) hg1
    rw [ht'7] at h7
    have := orderOf_dvd_of_pow_eq_one h7
    rw [hg] at this
    have hle := Nat.le_of_dvd (by norm_num) this
    have h2 : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    omega
  · calc g = g ^ (x * 7) * g ^ (y * 2 ^ e) := hg1
      _ = g ^ (x * 7) * t ^ ((y * u) % 7).toNat := by rw [hta']
      _ = t ^ ((y * u) % 7).toNat * g ^ (x * 7) := by
        rw [← hta']; exact hcomm.eq

end CFSG.LeanEval.Ore.P7
