module

public import TauCeti.Combinatorics.Young.Partitions
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Counting partitions

There are at most `2 ^ k` partitions of `k`, and at most `2 ^ k` partitions of `n` whose largest
part is `n - k`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), leaf `AltZeta`.

Reference: elementary; cf. Liebeck–Shalev, J. Algebra 276 (2004) §2.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open TauCeti

/-- The composition of `k` whose blocks are the decreasingly sorted parts of a partition. -/
def Nat.Partition.toComposition {k : ℕ} (μ : k.Partition) : Composition k where
  blocks := μ.parts.sort (· ≥ ·)
  blocks_pos := fun {_} hi => μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hi)
  blocks_sum := by
    rw [← Multiset.sum_coe, Multiset.sort_eq μ.parts]; exact μ.parts_sum

/-- A partition is determined by its decreasing composition. -/
theorem Nat.Partition.toComposition_injective (k : ℕ) :
    Function.Injective (Nat.Partition.toComposition (k := k)) := by
  intro μ ν h
  have h' : μ.parts.sort (· ≥ ·) = ν.parts.sort (· ≥ ·) := congrArg Composition.blocks h
  have := congrArg (fun l : List ℕ => (l : Multiset ℕ)) h'
  simp only [Multiset.sort_eq] at this
  exact Nat.Partition.ext this

/-- There are at most `2 ^ k` partitions of `k`. -/
theorem card_partition_le (k : ℕ) : Fintype.card k.Partition ≤ 2 ^ k := by
  calc Fintype.card k.Partition ≤ Fintype.card (Composition k) :=
        Fintype.card_le_of_injective _ (Nat.Partition.toComposition_injective k)
    _ = 2 ^ (k - 1) := composition_card k
    _ ≤ 2 ^ k := Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le _ _)

/-- The first row length of the diagram of a partition is its largest part (unless the partition is empty). -/
theorem parts_eq_zero_or_mem_of_rowLen {n : ℕ} (μ : n.Partition) :
    μ.parts = 0 ∨ (YoungDiagram.ofPartition μ).rowLen 0 ∈ μ.parts := by
  rw [YoungDiagram.rowLen_ofPartition]
  rcases h : μ.parts.sort (· ≥ ·) with _ | ⟨a, t⟩
  · left
    have := Multiset.sort_eq μ.parts (· ≥ ·)
    rw [h] at this
    exact this.symm
  · right
    have : a ∈ μ.parts.sort (· ≥ ·) := by rw [h]; simp
    simpa using (Multiset.mem_sort (· ≥ ·)).mp this

end NikolovSegal.KeyThm.T1
