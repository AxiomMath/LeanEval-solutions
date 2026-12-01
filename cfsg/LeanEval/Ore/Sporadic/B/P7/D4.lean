module

public import LeanEval.Ore.Sporadic.B.P7.Main
public import CFSG.Monster.GMS.Facts.BabyTables

/-!
# P7 for `B`: `hodd_7` modulo the named D4 statement `H_P7D4`

`H_P7D4 t`: for `t` of order 7, every `t^a · k` (`7 ∤ a`, `k ∈ C(t)` a nontrivial 2-element whose
involution power is not `BabyInv 1` = 2B) is a commutator.  `hodd7_B_of_D4` derives the
`Hyp7`-form (`hodd_7`) from it, with `zB` a 2B involution (`hzB : BabyInv 1 v → IsConj v zB`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7

open Subgroup CFSG.Blueprint CFSG.Monster.GMS

variable {G : Type*} [Group G]

/-- Generic core: for `t` of order 7 commuting with a 2-power-order `s ≠ 1` and `7 ∤ a`, the
element `t^a s` has even order and its involution power is that of `s`. -/
theorem d4_core (t s : G) (ht : orderOf t = 7) (hcomm : Commute t s) (n : ℕ)
    (hn : orderOf s = 2 ^ (n + 1)) {a : ℕ} (ha : ¬ 7 ∣ a) :
    orderOf (t ^ a * s) % 2 = 0 ∧
      (t ^ a * s) ^ (orderOf (t ^ a * s) / 2) = s ^ (orderOf s / 2) := by
  have ht7 : t ^ 7 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  have hc7 : (orderOf t).Coprime a := by
    rw [ht]; exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr ha
  have hoa : orderOf (t ^ a) = 7 := by rw [Nat.Coprime.orderOf_pow hc7, ht]
  have hco : (orderOf (t ^ a)).Coprime (orderOf s) := by
    rw [hoa, hn]; exact Nat.Coprime.pow_right _ (by norm_num)
  have hog : orderOf (t ^ a * s) = 7 * 2 ^ (n + 1) := by
    rw [(hcomm.pow_left a).orderOf_mul_eq_mul_orderOf_of_coprime hco, hoa, hn]
  have hs0 : s ^ (2 ^ (n + 1)) = 1 := by rw [← hn]; exact pow_orderOf_eq_one s
  have e : orderOf s / 2 = 2 ^ n := by rw [hn, pow_succ]; omega
  have e7 : 7 * 2 ^ (n + 1) / 2 = 7 * 2 ^ n := by rw [pow_succ]; omega
  refine ⟨by rw [hog, pow_succ]; omega, ?_⟩
  rw [hog, e7, (hcomm.pow_left a).mul_pow, e]
  have h1 : (t ^ a) ^ (7 * 2 ^ n) = 1 := by
    rw [← pow_mul, show a * (7 * 2 ^ n) = 7 * (a * 2 ^ n) by ring, pow_mul, ht7, one_pow]
  have h2 : s ^ (7 * 2 ^ n) = s ^ (2 ^ n) := by
    rw [show 7 * 2 ^ n = 2 ^ n + 2 ^ (n + 1) * 3 by ring, pow_add, pow_mul, hs0, one_pow,
      mul_one]
  rw [h1, h2, one_mul]

@[expose] def H_P7D4 (t : NativeSporadic.B) : Prop :=
  ∀ a : ℕ, ¬ 7 ∣ a → ∀ k ∈ centralizer ({t} : Set NativeSporadic.B), orderOf k ≠ 1 →
    (∃ n, orderOf k = 2 ^ n) → ¬ BabyInv 1 (k ^ (orderOf k / 2)) →
      t ^ a * k ∈ commutatorSet NativeSporadic.B

set_option maxRecDepth 4000 in
theorem hodd7_B_of_D4 (t zB : NativeSporadic.B) (ht : orderOf t = 7)
    (hzB : ∀ v, BabyInv 1 v → IsConj v zB) (h : H_P7D4 t) :
    ∀ g ∈ centralizer ({t} : Set NativeSporadic.B), Hyp7 t zB g →
      g ∈ commutatorSet NativeSporadic.B := by
  let ι := {s : NativeSporadic.B // s ∈ centralizer ({t} : Set NativeSporadic.B) ∧ s ≠ 1 ∧
    ∃ n, orderOf s = 2 ^ n}
  refine hodd7_B t zB ht (ι := ι) (fun j => j.1) (fun s hs h2 h1 => ?_) ?_
  · exact ⟨⟨s, hs, h1, h2⟩, 1, one_mem _, by simp⟩
  · rintro ⟨s, hsC, hs1, n, hn⟩ a hH
    obtain ⟨htg, -, -, h2B⟩ := hH
    have ht7 : t ^ 7 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
    have hn1 : 1 ≤ n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      exact hs1 (orderOf_eq_one_iff.mp (by simpa using hn))
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    by_cases ha : 7 ∣ a
    · exfalso
      obtain ⟨b, rfl⟩ := ha
      have h1 : t ^ (7 * b) = 1 := by rw [pow_mul, ht7, one_pow]
      rw [h1, one_mul] at htg
      have := orderOf_dvd_of_mem_zpowers htg
      rw [ht, hn] at this
      have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) this)
      omega
    · have hcomm : Commute t s := (mem_centralizer_singleton_iff.mp hsC).symm
      obtain ⟨hev, hkey⟩ := d4_core t s ht hcomm m hn ha
      exact h a ha s hsC (fun h1 => hs1 (orderOf_eq_one_iff.mp h1)) ⟨m + 1, hn⟩
        (fun hb => by
          have hconj : IsConj ((t ^ a * s) ^ (orderOf (t ^ a * s) / 2)) zB := by
            rw [hkey]; exact hzB _ hb
          exact h2B hev hconj)

end CFSG.LeanEval.Ore.P7
