module

public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
public import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
public import TauCeti.RepresentationTheory.CharacterTable.Table

/-!
# Degrees of the irreducible characters of `S_n`

The irreducible characters of `S_n` are indexed by partitions with degree `f^λ`
(`TauCeti.partitionEquivIrreducibleIndex`), so zeta sums over `Irr S_n` are sums over partitions.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), leaf `AltZeta`.

Reference: James–Kerber, *The representation theory of the symmetric group* (1981), Ch. 2; TauCeti `RepresentationTheory/Symmetric/Specht`.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open TauCeti

/-- The degree of the irreducible character attached to `μ` is the number of standard tableaux. -/
theorem characterDegree_eq_standardCount {n : ℕ} (μ : n.Partition) :
    characterDegree ℂ (G := Equiv.Perm (Fin n)) (partitionEquivIrreducibleIndex n μ) =
      standardCount (YoungDiagram.ofPartition μ) := by
  have h := irreducibleCharacter_one ℂ (G := Equiv.Perm (Fin n)) (partitionEquivIrreducibleIndex n μ)
  rw [irreducibleCharacter_partitionEquivIrreducibleIndex, spechtChar_one, finrank_spechtModule] at h
  exact_mod_cast h.symm

/-- Zeta sums for `S_n` as sums over partitions of `n`. -/
theorem sum_characterDegree_perm_eq (n s : ℕ) :
    ∑ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin n)))),
      ((characterDegree ℂ (G := Equiv.Perm (Fin n)) i : ℝ) ^ s)⁻¹ =
    ∑ μ : n.Partition, ((standardCount (YoungDiagram.ofPartition μ) : ℝ) ^ s)⁻¹ := by
  rw [← (partitionEquivIrreducibleIndex n).sum_comp]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [characterDegree_eq_standardCount]

end NikolovSegal.KeyThm.T1
