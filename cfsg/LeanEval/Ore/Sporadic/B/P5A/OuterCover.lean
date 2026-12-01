module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Class-cover of an index-two coset

`G` finite, `H ◁ G` of index two, pairwise non-conjugate `g k ∈ G ∖ H` with centraliser bounds `N k` and
`|H| ≤ Σ |G| / N k`.  Then every `x ∉ H` is conjugate to some `g k`.
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open Finset
open scoped Classical

theorem card_conj_class_ge {G : Type*} [Group G] [Fintype G] (g : G) (N : ℕ)
    (hc : Nat.card (Subgroup.centralizer ({g} : Set G)) ≤ N) :
    Fintype.card G / N ≤ (univ.filter fun x : G => IsConj g x).card := by
  classical
  have h1 := Subgroup.index_centralizer_eq_ncard g
  have h2 := Subgroup.card_mul_index (Subgroup.centralizer ({g} : Set G))
  have hset : conjugatesOf g = ((univ.filter fun x : G => IsConj g x : Finset G) : Set G) := by
    ext x
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact Iff.rfl
  rw [hset, Set.ncard_coe_finset] at h1
  rw [h1, Nat.card_eq_fintype_card (α := G)] at h2
  have hpos : 0 < Nat.card (Subgroup.centralizer ({g} : Set G)) := Nat.card_pos
  calc Fintype.card G / N ≤ Fintype.card G / Nat.card (Subgroup.centralizer ({g} : Set G)) :=
        Nat.div_le_div_left hc hpos
    _ = (univ.filter fun x : G => IsConj g x).card := by
        rw [← h2, Nat.mul_comm, Nat.mul_div_cancel _ hpos]

theorem outer_cover {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [H.Normal]
    (hH : Nat.card H * 2 = Fintype.card G) {m : ℕ} (g : Fin m → G) (N : Fin m → ℕ)
    (hout : ∀ k, g k ∉ H) (hcent : ∀ k, Nat.card (Subgroup.centralizer ({g k} : Set G)) ≤ N k)
    (hnc : ∀ j k, j ≠ k → ¬ IsConj (g j) (g k))
    (hsum : Nat.card H ≤ ∑ k, Fintype.card G / N k) :
    ∀ x, x ∉ H → ∃ k, IsConj (g k) x := by
  classical
  let S : Fin m → Finset G := fun k => univ.filter fun x : G => IsConj (g k) x
  have hS : ∀ k, Fintype.card G / N k ≤ (S k).card := fun k => card_conj_class_ge (g k) (N k) (hcent k)
  have hdisj : ∀ j ∈ (univ : Finset (Fin m)), ∀ k ∈ (univ : Finset (Fin m)), j ≠ k →
      Disjoint (S j) (S k) := by
    intro j _ k _ hjk
    rw [Finset.disjoint_left]
    intro x hxj hxk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxj hxk
    exact hnc j k hjk (hxj.trans hxk.symm)
  have hsubset : (univ.biUnion S) ⊆ (univ.filter fun x : G => x ∉ H) := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨k, hk⟩ := hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hxH
    obtain ⟨c, hc⟩ := isConj_iff.1 hk
    apply hout k
    have : g k = c⁻¹ * x * c⁻¹⁻¹ := by rw [← hc]; group
    rw [this]
    exact Subgroup.Normal.conj_mem inferInstance x hxH c⁻¹
  have hcardc : (univ.filter fun x : G => x ∉ H).card = Nat.card H := by
    have h1 : (univ.filter fun x : G => x ∈ H).card = Nat.card H := by
      have hcoe : ((univ.filter fun x : G => x ∈ H : Finset G) : Set G) = (H : Set G) := by
        ext x; simp
      rw [← Set.ncard_coe_finset, hcoe, ← Nat.card_coe_set_eq]
      rfl
    have h2 : (univ.filter fun x : G => x ∈ H).card + (univ.filter fun x : G => x ∉ H).card =
        Fintype.card G := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
        Finset.filter_union_filter_not_eq, Finset.card_univ]
    omega
  have hbig : Nat.card H ≤ (univ.biUnion S).card := by
    rw [Finset.card_biUnion hdisj]
    exact hsum.trans (Finset.sum_le_sum fun k _ => hS k)
  have heq : univ.biUnion S = (univ.filter fun x : G => x ∉ H) :=
    Finset.eq_of_subset_of_card_le hsubset (by rw [hcardc]; exact hbig)
  intro x hx
  have : x ∈ univ.biUnion S := by rw [heq]; simp [hx]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at this
  obtain ⟨k, hk⟩ := this
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact ⟨k, hk⟩

end CFSG.LeanEval.Ore.P5A
