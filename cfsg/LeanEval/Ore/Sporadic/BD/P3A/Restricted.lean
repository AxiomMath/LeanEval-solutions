module

public import LeanEval.Ore.Sporadic.BD.P3A.Split
public import LeanEval.Ore.Sporadic.BD.P3A.Arith

/-!
# P3A: restricted index-2 split

Only `g` with `t ∈ ⟨g⟩` are covered; for them `g = t^k q` has `3 ∤ o(q)`, `k ≢ 0 (3)`, and the
involution power of `g` is that of `q`.  The outer hypothesis is only needed for `t q` with `q`
satisfying `3 ∤ o(q)` and the predicate `Z` (e.g. "involution power is 2B") failing.
-/

public section

namespace CFSG.LeanEval.Ore.P3A

attribute [local instance] commutatorElement

open Subgroup

variable {G : Type*} [Group G] [Finite G]

theorem orderOf_mul_pow {t q : G} (ht : orderOf t = 3) (hc : Commute t q) (h3 : ¬ 3 ∣ orderOf q)
    {k : ℕ} (hk : ¬ 3 ∣ k) : orderOf (t ^ k * q) = 3 * orderOf q := by
  have ht3 : t ^ 3 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hk1 : t ^ k ≠ 1 := fun h => hk (by rw [← ht]; exact orderOf_dvd_of_pow_eq_one h)
  have hko : orderOf (t ^ k) = 3 := orderOf_eq_prime (by rw [← pow_mul, mul_comm, pow_mul, ht3, one_pow]) hk1
  rw [(hc.pow_left k).orderOf_mul_eq_mul_orderOf_of_coprime, hko]
  rw [hko]; exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3

theorem pow_half_eq {t q : G} (ht : orderOf t = 3) (hc : Commute t q) (h3 : ¬ 3 ∣ orderOf q)
    {k : ℕ} (hk : ¬ 3 ∣ k) {m : ℕ} (hm : orderOf q = 2 * m) :
    orderOf (t ^ k * q) = 6 * m ∧ (t ^ k * q) ^ (orderOf (t ^ k * q) / 2) = q ^ (orderOf q / 2) := by
  have ht3 : t ^ 3 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  have ho := orderOf_mul_pow ht hc h3 hk
  rw [hm] at ho
  have h6 : orderOf (t ^ k * q) = 6 * m := by rw [ho]; ring
  refine ⟨h6, ?_⟩
  have e1 : 6 * m / 2 = 3 * m := by omega
  have e2 : 2 * m / 2 = m := by omega
  have e3 : (t ^ k) ^ (3 * m) = 1 := by
    rw [← pow_mul, show k * (3 * m) = 3 * (k * m) by ring, pow_mul, ht3, one_pow]
  rw [h6, hm, e1, e2, (hc.pow_left k).mul_pow, e3, one_mul]
  have hq2 : (q ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← hm]; exact pow_orderOf_eq_one q
  rw [mul_comm 3 m, pow_mul, show (3 : ℕ) = 2 + 1 from rfl, pow_add, hq2, one_mul, pow_one]

/-- Restricted split.  `Z` is a predicate on involution powers (e.g. "conjugate to `zB`"). -/
theorem centralizer_subset_commutatorSet_restricted {t α : G} (ht : orderOf t = 3)
    (hα : α * t * α⁻¹ = t⁻¹) (K K0 : Subgroup G) (hK0 : K0 ≤ K)
    (htK : ∀ k ∈ K, t * k = k * t) (htn : t ∉ K) (hαK : ∀ k ∈ K, α * k = k * α)
    (hdec : ∀ g ∈ Subgroup.centralizer ({t} : Set G), ∃ k : ℕ, ∃ q ∈ K, g = t ^ k * q)
    (hOre : ∀ k ∈ K0, ∃ a ∈ K0, ∃ b ∈ K0, ⁅a, b⁆ = k) (Z : G → Prop)
    (hout : ∀ q ∈ K, q ∉ K0 → ¬ 3 ∣ orderOf q →
      (orderOf q % 2 = 0 → ¬ Z (q ^ (orderOf q / 2))) → t * q ∈ commutatorSet G) :
    ∀ g ∈ Subgroup.centralizer ({t} : Set G), t ∈ zpowers g →
      (orderOf g % 2 = 0 → ¬ Z (g ^ (orderOf g / 2))) → g ∈ commutatorSet G := by
  intro g hg htg hZ
  have ht3 : t ^ 3 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  obtain ⟨k, q, hq, hgq⟩ := hdec g hg
  by_cases hq0 : q ∈ K0
  · rw [hgq]
    refine pow_mul_mem_commutatorSet K0 t α 3 1 Nat.prime_three ht ?_ (by norm_num)
      (fun x hx => htK x (hK0 hx)) (fun x hx => hαK x (hK0 hx)) hOre k q hq0
    rw [hα, show (1 + 1 : ℕ) = 2 by rfl]
    exact (inv_eq_of_mul_eq_one_right (show t * t ^ 2 = 1 by
      rw [← pow_succ']; exact ht3))
  · have hk : ¬ 3 ∣ k := by
      intro hk
      obtain ⟨c, rfl⟩ := hk
      rw [pow_mul, ht3, one_pow, one_mul] at hgq
      subst hgq
      exact htn ((zpowers_le.2 hq) htg)
    have h3 : ¬ 3 ∣ orderOf q := not_three_dvd_orderOf ht K hq htn hgq (by rw [← hgq]; exact htg)
    have hc : Commute t q := htK q hq
    have hZq : orderOf q % 2 = 0 → ¬ Z (q ^ (orderOf q / 2)) := by
      intro he hz
      obtain ⟨m, hm⟩ : 2 ∣ orderOf q := Nat.dvd_of_mod_eq_zero he
      obtain ⟨h6, hpw⟩ := pow_half_eq ht hc h3 hk hm
      rw [← hgq] at h6 hpw
      refine hZ (by omega) ?_
      rw [hpw]; exact hz
    have h1 := hout q hq hq0 h3 hZq
    have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
    have hi : t ^ k = t ^ (k % 3) := by
      conv_lhs => rw [← Nat.mod_add_div k 3, pow_add, pow_mul, ht3, one_pow, mul_one]
    rw [hgq, hi]
    rcases hmod with h | h
    · rw [h, pow_one]; exact h1
    · rw [h]
      have := conj_mem_commutatorSet α h1
      have e : α * (t * q) * α⁻¹ = t ^ 2 * q := by
        calc α * (t * q) * α⁻¹ = (α * t * α⁻¹) * (α * q * α⁻¹) := by group
          _ = t⁻¹ * q := by rw [hα, hαK q hq]; group
          _ = t ^ 2 * q := by
            congr 1
            exact inv_eq_of_mul_eq_one_right (show t * t ^ 2 = 1 by rw [← pow_succ']; exact ht3)
      rwa [e] at this

end CFSG.LeanEval.Ore.P3A
