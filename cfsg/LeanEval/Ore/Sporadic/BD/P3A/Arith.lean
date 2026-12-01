module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# P3A: arithmetic of `g = t^k q`

For `t` of order 3, `q ∈ K` commuting with `t`, `t ∉ K`, `t ∈ ⟨g⟩`, `g = t^k q`:
`3 ∤ o(q)`, `3 ∤ k`, `o(g) = 3 o(q)` and `g^(o(g)/2) = q^(o(q)/2)` when `o(q)` is even.
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open Subgroup

variable {G : Type*} [Group G] [Finite G]

theorem sq_not_mem {t : G} (ht : orderOf t = 3) (K : Subgroup G) (htK : t ∉ K) : t ^ 2 ∉ K := by
  intro h
  apply htK
  have h3 : t ^ 3 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  have : t = (t ^ 2) ^ 2 := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, h3, one_mul, pow_one]
  rw [this]; exact K.pow_mem h 2

theorem not_three_dvd_orderOf {t q g : G} (ht : orderOf t = 3) (K : Subgroup G) (hq : q ∈ K)
    (htK : t ∉ K) {k : ℕ} (hg : g = t ^ k * q) (htg : t ∈ zpowers (t ^ k * q)) : ¬ 3 ∣ orderOf q := by
  classical
  subst hg
  haveI : Fintype G := Fintype.ofFinite G
  intro h3
  set q' := q ^ (orderOf q / 3) with hq'
  have hq'o : orderOf q' = 3 := orderOf_pow_orderOf_div (orderOf_pos q).ne' h3
  have hqmem : q ∈ zpowers (t ^ k * q) := by
    have h1 : t ^ k ∈ zpowers (t ^ k * q) := Subgroup.pow_mem _ htg k
    have := Subgroup.mul_mem _ (Subgroup.inv_mem _ h1) (mem_zpowers (t ^ k * q))
    rwa [inv_mul_cancel_left] at this
  have hq'K : q' ∈ K := K.pow_mem hq _
  have hq'g : q' ∈ zpowers (t ^ k * q) := Subgroup.pow_mem _ hqmem _
  have ht2 := sq_not_mem ht K htK
  let a : zpowers (t ^ k * q) := ⟨t, htg⟩
  let b : zpowers (t ^ k * q) := ⟨q', hq'g⟩
  have ha3 : a ^ 3 = 1 := Subtype.ext (by
    show t ^ 3 = 1; rw [← ht]; exact pow_orderOf_eq_one t)
  have hb3 : b ^ 3 = 1 := Subtype.ext (by
    show q' ^ 3 = 1; rw [← hq'o]; exact pow_orderOf_eq_one q')
  have ha1 : a ≠ 1 := fun h => by
    have : t = 1 := congrArg Subtype.val h
    rw [this, orderOf_one] at ht; omega
  have hb1 : b ≠ 1 := fun h => by
    have : q' = 1 := congrArg Subtype.val h
    rw [this, orderOf_one] at hq'o; omega
  have ha2 : a ^ 2 ≠ 1 := fun h => by
    have : t ^ 2 = 1 := congrArg Subtype.val h
    have := orderOf_dvd_of_pow_eq_one this
    rw [ht] at this; omega
  have hab : b ≠ a := fun h => htK (by
    have : q' = t := congrArg Subtype.val h
    rw [← this]; exact hq'K)
  have hab2 : b ≠ a ^ 2 := fun h => ht2 (by
    have : q' = t ^ 2 := congrArg Subtype.val h
    rw [← this]; exact hq'K)
  have haa : a ≠ a ^ 2 := fun h => by
    have : t = t ^ 2 := congrArg Subtype.val h
    have h2 : t = 1 := by
      have h' : t * t = t * 1 := by rw [mul_one, ← pow_two]; exact this.symm
      exact mul_left_cancel h'
    rw [h2, orderOf_one] at ht; omega
  have hsub : ({1, a, a ^ 2, b} : Finset (zpowers (t ^ k * q))) ⊆
      Finset.univ.filter (fun x : zpowers (t ^ k * q) => x ^ 3 = 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · exact ha3
    · rw [← pow_mul, mul_comm, pow_mul, ha3, one_pow]
    · exact hb3
  have hle := IsCyclic.card_pow_eq_one_le (α := zpowers (t ^ k * q)) (n := 3) (by norm_num)
  have hc := Finset.card_le_card hsub
  have hcard : ({1, a, a ^ 2, b} : Finset (zpowers (t ^ k * q))).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    all_goals simp [ha1.symm, ha2.symm, hb1.symm, haa, hab.symm, hab2.symm]
  omega

end CFSG.LeanEval.Ore.P3A
