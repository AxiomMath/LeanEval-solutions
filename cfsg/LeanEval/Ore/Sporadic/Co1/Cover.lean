module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import LeanEval.Ore.Sporadic.Criteria

/-!
# Class-partition criterion for Ore's conjecture

If `r i` (`i ∈ ι`) are pairwise non-conjugate commutators with centraliser orders at most `c i`
and `∑ |G| / c i ≥ |G|`, then every element of `G` is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore.Co1S

open Finset CFSG.LeanEval.Ore

theorem co1_class_cover_conj {G : Type*} [Group G] [Finite G]
    {ι : Type*} [Fintype ι] (r : ι → G) (c : ι → ℕ)
    (hC : ∀ i, Nat.card (Subgroup.centralizer ({r i} : Set G)) ≤ c i)
    (hd : ∀ i j, i ≠ j → ¬ IsConj (r i) (r j))
    (hs : Nat.card G ≤ ∑ i, Nat.card G / c i) :
    ∀ g : G, ∃ i, IsConj (r i) g := by
  classical
  haveI := Fintype.ofFinite G
  let F : ι → Finset G := fun i => Finset.univ.filter (fun g => IsConj (r i) g)
  have hF : ∀ i, Nat.card G / c i ≤ (F i).card := by
    intro i
    have h1 := Subgroup.index_centralizer_eq_ncard (r i)
    have h2 := Subgroup.card_mul_index (Subgroup.centralizer ({r i} : Set G))
    have hpos : 0 < Nat.card (Subgroup.centralizer ({r i} : Set G)) := Nat.card_pos
    have h3 : (conjugatesOf (r i)).ncard = (F i).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext g; simp [F, conjugatesOf]
    have h4 : Nat.card G / Nat.card (Subgroup.centralizer ({r i} : Set G)) = (F i).card := by
      rw [← h3, ← h1, ← h2, Nat.mul_div_cancel_left _ hpos]
    rw [← h4]
    exact Nat.div_le_div_left (hC i) hpos
  have hdisj : (Set.univ : Set ι).PairwiseDisjoint F := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro g hgi hgj
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hgi hgj
    exact hd i j hij (hgi.trans hgj.symm)
  have hcard : (Finset.univ.biUnion F).card = ∑ i, (F i).card :=
    Finset.card_biUnion (fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij)
  have hge : Fintype.card G ≤ (Finset.univ.biUnion F).card := by
    rw [hcard, ← Nat.card_eq_fintype_card]
    exact hs.trans (Finset.sum_le_sum fun i _ => hF i)
  have hall : Finset.univ.biUnion F = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hge)
  intro g
  have : g ∈ Finset.univ.biUnion F := hall ▸ Finset.mem_univ g
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 this
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ⟨i, hi⟩

theorem co1_class_cover_univ {G : Type*} [Group G] [Finite G]
    {ι : Type*} [Fintype ι] (r : ι → G) (c : ι → ℕ)
    (hr : ∀ i, r i ∈ commutatorSet G)
    (hC : ∀ i, Nat.card (Subgroup.centralizer ({r i} : Set G)) ≤ c i)
    (hd : ∀ i j, i ≠ j → ¬ IsConj (r i) (r j))
    (hs : Nat.card G ≤ ∑ i, Nat.card G / c i) :
    commutatorSet G = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨i, hi⟩ := co1_class_cover_conj r c hC hd hs g
  exact mem_commutatorSet_of_isConj hi (hr i)

end CFSG.LeanEval.Ore.Co1S
