module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import LeanEval.Ore.Sporadic.Criteria

/-!
# Ore by class counting

If non-trivial pairwise non-conjugate elements `g k` have centraliser bounds `N k` with
`|G| ≤ 1 + ∑ |G| / N k`, then every element is trivial or conjugate to some `g k`.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Finset

/-- Class-cover counting criterion: non-trivial pairwise non-conjugate `g k` with centraliser orders `≤ N k` and `|G| ≤ 1 + Σ |G| / N k` cover all non-identity conjugacy classes. -/
theorem class_cover {G : Type*} [Group G] [Fintype G] {m : ℕ} (g : Fin m → G) (N : Fin m → ℕ)
    (hne : ∀ k, g k ≠ 1)
    (hcent : ∀ k, Nat.card (Subgroup.centralizer ({g k} : Set G)) ≤ N k)
    (hnc : ∀ j k, j ≠ k → ¬ IsConj (g j) (g k))
    (hsum : Fintype.card G ≤ 1 + ∑ k, Fintype.card G / N k) :
    ∀ x : G, x = 1 ∨ ∃ k, IsConj (g k) x := by
  classical
  let S : Fin m → Finset G := fun k => univ.filter fun x => IsConj (g k) x
  have hS : ∀ k, Fintype.card G / N k ≤ (S k).card := by
    intro k
    have h1 := Subgroup.index_centralizer_eq_ncard (g k)
    have h2 := Subgroup.card_mul_index (Subgroup.centralizer ({g k} : Set G))
    have hset : conjugatesOf (g k) = ((S k : Finset G) : Set G) := by
      ext x
      simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact Iff.rfl
    rw [hset, Set.ncard_coe_finset] at h1
    rw [h1, Nat.card_eq_fintype_card (α := G)] at h2
    have hpos : 0 < Nat.card (Subgroup.centralizer ({g k} : Set G)) := Nat.card_pos
    have hc := hcent k
    calc Fintype.card G / N k ≤ Fintype.card G / Nat.card (Subgroup.centralizer ({g k} : Set G)) :=
          Nat.div_le_div_left hc hpos
      _ = (S k).card := by
          rw [← h2, Nat.mul_comm, Nat.mul_div_cancel _ hpos]
  have hdisj : ∀ j k, j ≠ k → Disjoint (S j) (S k) := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro x hxj hxk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxj hxk
    exact hnc j k hjk (hxj.trans hxk.symm)
  have hone : ∀ k, (1 : G) ∉ S k := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact hne k (isConj_one_right.1 hk.symm)
  let U : Finset G := insert 1 (univ.biUnion S)
  have hU : U.card = 1 + ∑ k, (S k).card := by
    unfold U
    rw [Finset.card_insert_of_notMem, Finset.card_biUnion]
    · omega
    · intro j _ k _ hjk; exact hdisj j k hjk
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact hone
  have hle : Fintype.card G ≤ U.card := by
    rw [hU]
    refine le_trans hsum ?_
    have := Finset.sum_le_sum (fun k (_ : k ∈ (univ : Finset (Fin m))) => hS k)
    omega
  have hU' : U = univ := Finset.eq_univ_of_card U (le_antisymm (Finset.card_le_univ U) hle)
  intro x
  have hx : x ∈ U := by rw [hU']; exact mem_univ x
  simp only [U, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, S,
    Finset.mem_filter] at hx
  rcases hx with h | ⟨k, hk⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, hk⟩

/-- Ore from a class cover: if every element is trivial or conjugate to some `g k` and each `g k` is a commutator, then `commutatorSet G = univ`. -/
theorem ore_of_class_cover {G : Type*} [Group G] [Fintype G] {m : ℕ} (g : Fin m → G)
    (hcov : ∀ x : G, x = 1 ∨ ∃ k, IsConj (g k) x) (hcomm : ∀ k, g k ∈ commutatorSet G) :
    commutatorSet G = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  rcases hcov x with rfl | ⟨k, hk⟩
  · exact ⟨1, 1, by simp⟩
  · exact mem_commutatorSet_of_isConj hk (hcomm k)

end CFSG.LeanEval.Ore.CertKitBig
