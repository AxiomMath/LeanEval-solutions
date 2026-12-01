module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Tactic.Group

/-!
# Generic: the quaternion group `Q₈ = ⟨i, j⟩` from `i⁴ = 1`, `j² = i²`, `j i j⁻¹ = i⁻¹`, `i² ≠ 1`
-/

public section

namespace CFSG.LeanEval.Ore.J4P11A

open Subgroup

variable {G : Type*} [Group G] {i j : G}

/-- the normal form `i^a j^b`, `a < 4`, `b < 2` -/
theorem q8_mem (hi4 : i ^ 4 = 1) (hj : j ^ 2 = i ^ 2) (hji : j * i * j⁻¹ = i⁻¹) {x : G}
    (hx : x ∈ closure ({i, j} : Set G)) : ∃ a b : ℕ, a < 4 ∧ b < 2 ∧ x = i ^ a * j ^ b := by
  have hinv : i⁻¹ = i ^ 3 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ']; exact hi4
  have hji' : j * i = i ^ 3 * j := by
    rw [← hinv, ← hji]; group
  have red : ∀ n : ℕ, i ^ n = i ^ (n % 4) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hi4, one_pow, one_mul]
  have hj4 : j ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hj, ← pow_mul]; exact hi4
  have hjinv : j⁻¹ = j ^ 3 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ']; exact hj4
  let P : G → Prop := fun x => ∃ a b : ℕ, a < 4 ∧ b < 2 ∧ x = i ^ a * j ^ b
  have ri : ∀ x, P x → P (x * i) := by
    rintro x ⟨a, b, ha, hb, rfl⟩
    rcases Nat.lt_or_ge b 1 with h0 | h1
    · obtain rfl : b = 0 := by omega
      exact ⟨(a + 1) % 4, 0, Nat.mod_lt _ (by norm_num), by norm_num, by
        rw [← red]; simp [pow_succ]⟩
    · obtain rfl : b = 1 := by omega
      refine ⟨(a + 3) % 4, 1, Nat.mod_lt _ (by norm_num), by norm_num, ?_⟩
      rw [← red, pow_add]
      calc i ^ a * j ^ 1 * i = i ^ a * (j * i) := by group
        _ = i ^ a * i ^ 3 * j ^ 1 := by rw [hji']; group
  have rj : ∀ x, P x → P (x * j) := by
    rintro x ⟨a, b, ha, hb, rfl⟩
    rcases Nat.lt_or_ge b 1 with h0 | h1
    · obtain rfl : b = 0 := by omega
      exact ⟨a, 1, ha, by norm_num, by simp⟩
    · obtain rfl : b = 1 := by omega
      refine ⟨(a + 2) % 4, 0, Nat.mod_lt _ (by norm_num), by norm_num, ?_⟩
      rw [← red, pow_add]
      calc i ^ a * j ^ 1 * j = i ^ a * j ^ 2 := by group
        _ = i ^ a * i ^ 2 * j ^ 0 := by rw [hj]; group
  have hP := Subgroup.closure_induction_right (p := fun x _ => P x)
    ⟨0, 0, by norm_num, by norm_num, by simp⟩ ?_ ?_ hx
  · exact hP
  · rintro x - y hy hPx
    rcases hy with h | h
    · rw [h]; exact ri x hPx
    · rw [Set.mem_singleton_iff.1 h]; exact rj x hPx
  · rintro x - y hy hPx
    rcases hy with h | h
    · rw [h, hinv]
      have e : x * i ^ 3 = x * i * i * i := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [e]; exact ri _ (ri _ (ri _ hPx))
    · rw [Set.mem_singleton_iff.1 h, hjinv]
      have e : x * j ^ 3 = x * j * j * j := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [e]; exact rj _ (rj _ (rj _ hPx))

/-- the order of `⟨i, j⟩` is `8` -/
theorem q8_card [Finite G] (hi4 : i ^ 4 = 1) (hj : j ^ 2 = i ^ 2) (hji : j * i * j⁻¹ = i⁻¹) (hi2 : i ^ 2 ≠ 1) :
    Nat.card (closure ({i, j} : Set G)) = 8 := by
  have hmem : ∀ x : closure ({i, j} : Set G), ∃ p : Fin 4 × Fin 2,
      (x : G) = i ^ (p.1 : ℕ) * j ^ (p.2 : ℕ) := fun x => by
    obtain ⟨a, b, ha, hb, h⟩ := q8_mem hi4 hj hji x.2
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), h⟩
  let f : closure ({i, j} : Set G) → Fin 4 × Fin 2 := fun x => Classical.choose (hmem x)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    rw [Classical.choose_spec (hmem x), Classical.choose_spec (hmem y)]
    have : Classical.choose (hmem x) = Classical.choose (hmem y) := hxy
    rw [this]
  have hle : Nat.card (closure ({i, j} : Set G)) ≤ 8 := by
    have := Nat.card_le_card_of_injective f hf
    simpa using this
  -- lower bound: `⟨i⟩` has order 4 and is proper
  have hi : orderOf i = 4 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) hi4 ?_
    intro p hp hpd
    have : p = 2 := by
      have hp4 : p ∣ 2 ^ 2 := by simpa using hpd
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hp4)
    subst this
    simpa using hi2
  have hzi : zpowers i ≤ closure ({i, j} : Set G) := (zpowers_le).2 (subset_closure (Or.inl rfl))
  have h4 : 4 ∣ Nat.card (closure ({i, j} : Set G)) := by
    have := Subgroup.card_dvd_of_le hzi
    rwa [Nat.card_zpowers, hi] at this
  have hjn : j ∉ zpowers i := by
    intro hjm
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hjm
    have hc : j * i = i * j := by rw [← hk]; exact ((Commute.refl i).zpow_left k).eq
    have : i = i⁻¹ := by
      calc i = j * i * j⁻¹ := by rw [hc]; group
        _ = i⁻¹ := hji
    apply hi2
    calc i ^ 2 = i * i := pow_two i
      _ = i * i⁻¹ := by rw [← this]
      _ = 1 := by group
  have hne : zpowers i ≠ closure ({i, j} : Set G) := by
    intro h
    exact hjn (h ▸ subset_closure (Or.inr rfl))
  have hlt : Nat.card (zpowers i) < Nat.card (closure ({i, j} : Set G)) := by
    have := Subgroup.card_le_of_le hzi
    rcases this.lt_or_eq with h | h
    · exact h
    · exact absurd (Subgroup.eq_of_le_of_card_ge hzi h.symm.le) hne
  rw [Nat.card_zpowers, hi] at hlt
  obtain ⟨m, hm⟩ := h4
  omega

end CFSG.LeanEval.Ore.J4P11A
