module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairRelabelling

@[expose] public section

/-! Normal-form evaluation with shallow orbit-pair relabelling. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def checkNormalFormRowsOrbitPair {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n))
    (rows candidates : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) : Bool :=
  checkedAllBalanced rows fun y =>
    checkedAllBalanced candidates fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcomeListOrbitPairFast root ⟨x, y, z⟩ models

def checkNormalFormOrbitPair {n : ℕ} (root : Fin n)
    (x : Equiv.Perm (Fin n)) (models : List (PermTriple n)) : Bool :=
  checkNormalFormRowsOrbitPair root x (compatibleInvolutions x)
    (compatibleInvolutions x) models

theorem checkNormalFormRowsOrbitPair_eq_true_iff {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) :
    checkNormalFormRowsOrbitPair root x rows candidates models = true ↔
      ∀ y ∈ rows, ∀ z ∈ candidates,
        (!decide ((y * z) ^ 3 = 1) ||
          checkedOutcomeListOrbitPairFast root ⟨x, y, z⟩ models) = true := by
  simp only [checkNormalFormRowsOrbitPair,
    checkedAllBalanced_eq_all, List.all_eq_true]

theorem checkNormalFormRowsOrbitPair_eq_true_of_split {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (Equiv.Perm (Fin n)))
    (models : List (PermTriple n)) (rowSplit candidateSplit : ℕ)
    (h00 : checkNormalFormRowsOrbitPair root x
      (rows.take rowSplit) (candidates.take candidateSplit) models = true)
    (h01 : checkNormalFormRowsOrbitPair root x
      (rows.take rowSplit) (candidates.drop candidateSplit) models = true)
    (h10 : checkNormalFormRowsOrbitPair root x
      (rows.drop rowSplit) (candidates.take candidateSplit) models = true)
    (h11 : checkNormalFormRowsOrbitPair root x
      (rows.drop rowSplit) (candidates.drop candidateSplit) models = true) :
    checkNormalFormRowsOrbitPair root x rows candidates models = true := by
  rw [checkNormalFormRowsOrbitPair_eq_true_iff]
  intro y hy z hz
  have hy' : y ∈ rows.take rowSplit ∨ y ∈ rows.drop rowSplit := by
    rw [← List.mem_append, List.take_append_drop]
    exact hy
  have hz' : z ∈ candidates.take candidateSplit ∨
      z ∈ candidates.drop candidateSplit := by
    rw [← List.mem_append, List.take_append_drop]
    exact hz
  rcases hy' with hyTake | hyDrop <;>
    rcases hz' with hzTake | hzDrop
  · exact (checkNormalFormRowsOrbitPair_eq_true_iff
      root x _ _ models).mp h00 y hyTake z hzTake
  · exact (checkNormalFormRowsOrbitPair_eq_true_iff
      root x _ _ models).mp h01 y hyTake z hzDrop
  · exact (checkNormalFormRowsOrbitPair_eq_true_iff
      root x _ _ models).mp h10 y hyDrop z hzTake
  · exact (checkNormalFormRowsOrbitPair_eq_true_iff
      root x _ _ models).mp h11 y hyDrop z hzDrop

theorem normalFormLogicalOutcome_of_checkNormalFormOrbitPair {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n))
    (hcheck : checkNormalFormOrbitPair root x models = true)
    (y z : Equiv.Perm (Fin n))
    (hy : y ∈ compatibleInvolutions x)
    (hz : z ∈ compatibleInvolutions x)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨x, y, z⟩ models := by
  have hout := (checkNormalFormRowsOrbitPair_eq_true_iff
    root x (compatibleInvolutions x) (compatibleInvolutions x) models).mp
      hcheck y hy z hz
  simp only [hyz, decide_true, Bool.not_true, Bool.false_or] at hout
  rcases outcome_of_checkedOutcomeListOrbitPairFast
      root ⟨x, y, z⟩ models hout with hinvariant | hrecorded
  · exact Or.inl ⟨checkedOrbit root ⟨x, y, z⟩, hinvariant⟩
  · exact Or.inr hrecorded

private theorem reverse_mul_cube_eq_one_orbitPair {G : Type*} [Group G]
    (y z : G) (h : (y * z) ^ 3 = 1) : (z * y) ^ 3 = 1 := by
  calc
    (z * y) ^ 3 = (y⁻¹ * (y * z) * (y⁻¹)⁻¹) ^ 3 := by group
    _ = y⁻¹ * (y * z) ^ 3 * (y⁻¹)⁻¹ := conj_pow
    _ = 1 := by rw [h]; simp

/-- Extract a logical outcome from an upper-triangular grid of explicit
candidate blocks.  This is the permutation-list analogue of the terminal
frontier wrapper and is useful when a branchwise materialization is already
available. -/
theorem normalFormLogicalOutcome_of_orbitPairUpperBlockGrid {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n))
    (hclosed : SwapYZClosedModels models)
    (blockCount : ℕ)
    (blocks : Fin blockCount → List (Equiv.Perm (Fin n)))
    (hcover : (List.ofFn blocks).flatten = compatibleInvolutions x)
    (hblocks : ∀ i j : Fin blockCount, i.val ≤ j.val →
      checkNormalFormRowsOrbitPair root x (blocks i) (blocks j)
        models = true)
    (y z : Equiv.Perm (Fin n))
    (hy : y ∈ compatibleInvolutions x)
    (hz : z ∈ compatibleInvolutions x)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨x, y, z⟩ models := by
  rw [← hcover] at hy hz
  rcases List.mem_flatten.mp hy with ⟨rowBlock, hrowBlock, hy⟩
  rcases List.mem_flatten.mp hz with
    ⟨candidateBlock, hcandidateBlock, hz⟩
  rcases List.mem_ofFn.mp hrowBlock with ⟨i, rfl⟩
  rcases List.mem_ofFn.mp hcandidateBlock with ⟨j, rfl⟩
  rcases le_total i.val j.val with hij | hji
  · have hout :=
      (checkNormalFormRowsOrbitPair_eq_true_iff
        root x (blocks i) (blocks j) models).mp
        (hblocks i j hij) y hy z hz
    simp only [hyz, decide_true, Bool.not_true, Bool.false_or] at hout
    rcases outcome_of_checkedOutcomeListOrbitPairFast
        root ⟨x, y, z⟩ models hout with hinvariant | hrecorded
    · exact Or.inl ⟨checkedOrbit root ⟨x, y, z⟩, hinvariant⟩
    · exact Or.inr hrecorded
  · have hzy : (z * y) ^ 3 = 1 :=
      reverse_mul_cube_eq_one_orbitPair y z hyz
    have hout :=
      (checkNormalFormRowsOrbitPair_eq_true_iff
        root x (blocks j) (blocks i) models).mp
        (hblocks j i hji) z hz y hy
    simp only [hzy, decide_true, Bool.not_true, Bool.false_or] at hout
    apply normalFormLogicalOutcome_of_swapYZ
      ⟨x, y, z⟩ models hclosed
    rcases outcome_of_checkedOutcomeListOrbitPairFast
        root ⟨x, z, y⟩ models hout with hinvariant | hrecorded
    · exact Or.inl ⟨checkedOrbit root ⟨x, z, y⟩, hinvariant⟩
    · exact Or.inr hrecorded

end

end Submission.Section7LowIndexSearch
