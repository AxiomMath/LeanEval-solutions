module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# Explicit permutations of `Fin 11` with prescribed cycle structure

`repOf s p` is the product of the consecutive blocks `[s, s+p₀)`, `[s+p₀, s+p₀+p₁)`, … (each a
cycle `formPerm`).  Its cycle type is the multiset of parts `≥ 2`.
-/

public section

namespace CFSG.LeanEval.Ore.LyA11

open Equiv Perm

/-- The block `s, s+1, …, s+k-1` as a list of elements of `Fin 11`. -/
@[expose] def blockList (s k : ℕ) : List (Fin 11) := (List.range k).map fun i => Fin.ofNat 11 (s + i)

/-- The cycle on the block. -/
@[expose] def blockPerm (s k : ℕ) : Perm (Fin 11) := (blockList s k).formPerm

/-- Product of consecutive blocks. -/
@[expose] def repOf : ℕ → List ℕ → Perm (Fin 11)
  | _, [] => 1
  | s, k :: p => blockPerm s k * repOf (s + k) p

theorem val_blockList {s k : ℕ} (h : s + k ≤ 11) {x : Fin 11} (hx : x ∈ blockList s k) :
    s ≤ x.val ∧ x.val < s + k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have hi' := List.mem_range.1 hi
  simp only [Fin.ofNat, Fin.val_mk]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem nodup_blockList {s k : ℕ} (h : s + k ≤ 11) : (blockList s k).Nodup := by
  unfold blockList
  refine List.Nodup.map_on ?_ (List.nodup_range)
  intro i hi j hj hij
  have hi' := List.mem_range.1 hi
  have hj' := List.mem_range.1 hj
  have := congrArg Fin.val hij
  simp only [Fin.ofNat, Fin.val_mk] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem length_blockList (s k : ℕ) : (blockList s k).length = k := by
  simp [blockList]

theorem support_blockPerm_subset {s k : ℕ} (h : s + k ≤ 11) :
    ∀ x ∈ (blockPerm s k).support, s ≤ x.val ∧ x.val < s + k := by
  intro x hx
  exact val_blockList h (by
    have := List.support_formPerm_le (blockList s k) hx
    simpa using this)

theorem cycleType_blockPerm {s k : ℕ} (h : s + k ≤ 11) :
    (blockPerm s k).cycleType = if 2 ≤ k then {k} else 0 := by
  unfold blockPerm
  split_ifs with hk
  · have hl := nodup_blockList h
    have hn : 2 ≤ (blockList s k).length := by rw [length_blockList]; exact hk
    rw [(List.isCycle_formPerm hl hn).cycleType, List.support_formPerm_of_nodup _ hl, ]
    · rw [List.toFinset_card_of_nodup hl, length_blockList]
    · intro x hx; rw [hx] at hn; simp at hn
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · simp [blockList]
    · simp [blockList, List.formPerm_singleton]

theorem support_repOf_subset : ∀ (p : List ℕ) (s : ℕ), s + p.sum ≤ 11 →
    ∀ x ∈ (repOf s p).support, s ≤ x.val
  | [], s, _ => by intro x hx; simp [repOf] at hx
  | k :: p, s, h => by
    intro x hx
    have hs := Equiv.Perm.support_mul_le _ _ hx
    rcases Finset.mem_union.1 hs with h1 | h1
    · exact (support_blockPerm_subset (by simp at h; omega) x h1).1
    · have := support_repOf_subset p (s + k) (by simp at h; omega) x h1
      omega

theorem cycleType_repOf : ∀ (p : List ℕ) (s : ℕ), s + p.sum ≤ 11 →
    (repOf s p).cycleType = ((p.filter (fun k => 2 ≤ k) : List ℕ) : Multiset ℕ)
  | [], s, _ => by simp [repOf]
  | k :: p, s, h => by
    have h' : s + k + p.sum ≤ 11 := by simp at h; omega
    have hd : Disjoint (blockPerm s k) (repOf (s + k) p) := by
      rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_left]
      intro x hx hx'
      have a := (support_blockPerm_subset (by omega) x hx).2
      have b := support_repOf_subset p (s + k) h' x hx'
      omega
    rw [repOf, hd.cycleType_mul, cycleType_blockPerm (by omega), cycleType_repOf p (s + k) h']
    by_cases hk : 2 ≤ k
    · simp [hk, List.filter_cons]
    · simp [hk, List.filter_cons]

end CFSG.LeanEval.Ore.LyA11
