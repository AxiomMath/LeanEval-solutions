module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Ore conjecture for permutation groups by a counting certificate

If `G ≤ Perm (Fin n)` has `Nat.card G ≤ N` and we exhibit `N` pairs `(a, b)` of elements of `G`
whose commutators have strictly increasing codes, then every element of `G` is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic

open Equiv

attribute [local instance] commutatorElement

@[expose] def pcomm {n : ℕ} (p : Perm (Fin n) × Perm (Fin n)) : Perm (Fin n) := ⁅p.1, p.2⁆

theorem commutatorSet_eq_univ_of_pairs {n N : ℕ} (G : Subgroup (Perm (Fin n)))
    (hcard : Nat.card G ≤ N) (P : List (Perm (Fin n) × Perm (Fin n)))
    (hG : ∀ p ∈ P, p.1 ∈ G ∧ p.2 ∈ G) (hlen : P.length = N)
    (c : Perm (Fin n) → ℕ)
    (hchain : (P.map (fun p => c (pcomm p))).IsChain (· < ·)) :
    commutatorSet G = Set.univ := by
  classical
  have hpw : (P.map (fun p => c (pcomm p))).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp hchain
  have hnd : (P.map (fun p => c (pcomm p))).Nodup := hpw.imp (fun h => h.ne)
  have hnd2 : (P.map pcomm).Nodup := by
    have : P.map (fun p => c (pcomm p)) = (P.map pcomm).map c := by
      simp [Function.comp_def]
    rw [this] at hnd
    exact List.Nodup.of_map _ hnd
  set S : Finset (Perm (Fin n)) := (P.map pcomm).toFinset with hS
  have hScard : S.card = N := by
    rw [hS, List.toFinset_card_of_nodup hnd2, List.length_map, hlen]
  have hSG : S ⊆ (G : Set (Perm (Fin n))).toFinset := by
    intro x hx
    rw [hS, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    simp only [Set.mem_toFinset, SetLike.mem_coe]
    have h1 := (hG p hp).1
    have h2 := (hG p hp).2
    show ⁅p.1, p.2⁆ ∈ G
    rw [commutatorElement_def]
    exact G.mul_mem (G.mul_mem (G.mul_mem h1 h2) (G.inv_mem h1)) (G.inv_mem h2)
  have hGcard : ((G : Set (Perm (Fin n))).toFinset).card ≤ N := by
    rw [Set.toFinset_card]
    simpa [Nat.card_eq_fintype_card] using hcard
  have hEq : S = (G : Set (Perm (Fin n))).toFinset :=
    Finset.eq_of_subset_of_card_le hSG (by rw [hScard]; exact hGcard)
  refine Set.eq_univ_of_forall fun g => ?_
  have hg : g.1 ∈ S := by
    rw [hEq]; simp
  rw [hS, List.mem_toFinset, List.mem_map] at hg
  obtain ⟨p, hp, hpg⟩ := hg
  exact mem_commutatorSet_iff.2 ⟨⟨p.1, (hG p hp).1⟩, ⟨p.2, (hG p hp).2⟩, Subtype.ext hpg⟩

end CFSG.LeanEval.Ore.Sporadic
