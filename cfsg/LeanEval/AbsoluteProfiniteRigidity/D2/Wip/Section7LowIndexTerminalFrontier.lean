module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12SwapSymmetry

@[expose] public section

/-!
# Terminal frontier evaluation

At a fully expanded frontier every retained state has empty `remaining`.
The ordinary state checker redundantly reruns the partial-cube test before
visiting its unique value.  The checker below visits that value directly;
membership in the state's candidate list is enough to justify the step.
-/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels
open Submission.Section7PermutationTransitivity

noncomputable section

theorem partialCubeCompatibleB_empty_eq_true_iff {n : ℕ}
    (x b : Equiv.Perm (Fin n)) :
    partialCubeCompatibleB x b [] = true ↔ (b * x⁻¹) ^ 3 = 1 := by
  constructor
  · intro h
    rw [partialCubeCompatibleB, List.all_eq_true] at h
    apply Equiv.ext
    intro i
    have hi := h i (by simp)
    simp only [List.not_mem_nil, decide_false, Bool.false_or,
      decide_eq_true_eq] at hi
    simpa [pow_succ, Equiv.Perm.mul_apply] using hi
  · intro h
    apply partialCubeCompatibleB_eq_true
    apply partialCubeCompatible_of_agrees h
    intro i hi
    rfl

def terminalCubeCompatibleB {n : ℕ}
    (y z : Equiv.Perm (Fin n)) : Bool :=
  partialCubeCompatibleB z⁻¹ y []

theorem terminalCubeCompatibleB_eq_true_iff {n : ℕ}
    (y z : Equiv.Perm (Fin n)) :
    terminalCubeCompatibleB y z = true ↔ (y * z) ^ 3 = 1 := by
  rw [terminalCubeCompatibleB,
    partialCubeCompatibleB_empty_eq_true_iff]
  simp

def checkNormalFormTerminalStateListsFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n)) : Bool :=
  checkedAllBalanced rows fun row =>
    checkedAllBalanced candidates fun candidate =>
      !terminalCubeCompatibleB row.value candidate.value ||
        checkedOutcomeListFast root
          ⟨x, row.value, candidate.value⟩ models

theorem checkNormalFormTerminalStateListsFast_eq_true_iff {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n)) :
    checkNormalFormTerminalStateListsFast root x rows candidates models =
        true ↔
      ∀ row ∈ rows, ∀ candidate ∈ candidates,
        (!terminalCubeCompatibleB row.value candidate.value ||
          checkedOutcomeListFast root
            ⟨x, row.value, candidate.value⟩ models) = true := by
  simp only [checkNormalFormTerminalStateListsFast,
    checkedAllBalanced_eq_all, List.all_eq_true]

theorem checkNormalFormTerminalStateListsFast_eq_true_of_split {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n)) (rowSplit candidateSplit : ℕ)
    (h00 : checkNormalFormTerminalStateListsFast root x
      (rows.take rowSplit) (candidates.take candidateSplit) models = true)
    (h01 : checkNormalFormTerminalStateListsFast root x
      (rows.take rowSplit) (candidates.drop candidateSplit) models = true)
    (h10 : checkNormalFormTerminalStateListsFast root x
      (rows.drop rowSplit) (candidates.take candidateSplit) models = true)
    (h11 : checkNormalFormTerminalStateListsFast root x
      (rows.drop rowSplit) (candidates.drop candidateSplit) models = true) :
    checkNormalFormTerminalStateListsFast root x rows candidates models =
      true := by
  rw [checkNormalFormTerminalStateListsFast_eq_true_iff]
  intro row hrow candidate hcandidate
  have hrow' : row ∈ rows.take rowSplit ∨ row ∈ rows.drop rowSplit := by
    rw [← List.mem_append, List.take_append_drop]
    exact hrow
  have hcandidate' :
      candidate ∈ candidates.take candidateSplit ∨
        candidate ∈ candidates.drop candidateSplit := by
    rw [← List.mem_append, List.take_append_drop]
    exact hcandidate
  rcases hrow' with hrowTake | hrowDrop <;>
    rcases hcandidate' with hcandidateTake | hcandidateDrop
  · exact (checkNormalFormTerminalStateListsFast_eq_true_iff
      root x _ _ models).mp h00 row hrowTake candidate hcandidateTake
  · exact (checkNormalFormTerminalStateListsFast_eq_true_iff
      root x _ _ models).mp h01 row hrowTake candidate hcandidateDrop
  · exact (checkNormalFormTerminalStateListsFast_eq_true_iff
      root x _ _ models).mp h10 row hrowDrop candidate hcandidateTake
  · exact (checkNormalFormTerminalStateListsFast_eq_true_iff
      root x _ _ models).mp h11 row hrowDrop candidate hcandidateDrop

theorem eq_value_of_mem_terminalStateCandidates {n : ℕ}
    (x : Equiv.Perm (Fin n)) (state : InvolutionFrontierState n)
    (hterminal : state.remaining = [])
    (y : Equiv.Perm (Fin n)) (hy : y ∈ state.candidates x) :
    y = state.value := by
  rcases state with ⟨fuel, remaining, value⟩
  simp only at hterminal
  subst remaining
  cases fuel with
  | zero =>
      simp [InvolutionFrontierState.candidates,
        compatibleInvolutionsAux] at hy
  | succ fuel =>
      simp [InvolutionFrontierState.candidates,
        compatibleInvolutionsAux] at hy
      exact hy.2

theorem normalFormLogicalOutcome_of_checkedOutcomeListFast {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n))
    (h : checkedOutcomeListFast root source models = true) :
    NormalFormLogicalOutcome source models := by
  rcases outcome_of_checkedOutcomeListFast root source models h with
    hinvariant | hrecorded
  · exact Or.inl ⟨checkedOrbit root source, hinvariant⟩
  · exact Or.inr hrecorded

private theorem reverse_mul_cube_eq_one_terminal {G : Type*} [Group G]
    (y z : G) (h : (y * z) ^ 3 = 1) : (z * y) ^ 3 = 1 := by
  calc
    (z * y) ^ 3 = (y⁻¹ * (y * z) * (y⁻¹)⁻¹) ^ 3 := by group
    _ = y⁻¹ * (y * z) ^ 3 * (y⁻¹)⁻¹ := conj_pow
    _ = 1 := by rw [h]; simp

theorem normalFormLogicalOutcome_of_terminalFrontierUpperBlockGrid
    {n : ℕ} (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n))
    (hclosed : SwapYZClosedModels models)
    (states : List (InvolutionFrontierState n))
    (blockCount : ℕ)
    (blocks : Fin blockCount → List (InvolutionFrontierState n))
    (hcover : (List.ofFn blocks).flatten = states)
    (hterminal : ∀ i : Fin blockCount, ∀ state ∈ blocks i,
      state.remaining = [])
    (hblocks : ∀ i j : Fin blockCount, i.val ≤ j.val →
      checkNormalFormTerminalStateListsFast root x (blocks i) (blocks j)
        models = true)
    (y z : Equiv.Perm (Fin n))
    (hy : y ∈ states.flatMap (InvolutionFrontierState.candidates x))
    (hz : z ∈ states.flatMap (InvolutionFrontierState.candidates x))
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨x, y, z⟩ models := by
  rcases List.mem_flatMap.mp hy with ⟨row, hrow, hy⟩
  rcases List.mem_flatMap.mp hz with
    ⟨candidate, hcandidate, hz⟩
  rw [← hcover] at hrow hcandidate
  rcases List.mem_flatten.mp hrow with ⟨rowBlock, hrowBlock, hrow⟩
  rcases List.mem_flatten.mp hcandidate with
    ⟨candidateBlock, hcandidateBlock, hcandidate⟩
  rcases List.mem_ofFn.mp hrowBlock with ⟨i, rfl⟩
  rcases List.mem_ofFn.mp hcandidateBlock with ⟨j, rfl⟩
  have hyvalue := eq_value_of_mem_terminalStateCandidates x row
    (hterminal i row hrow) y hy
  have hzvalue := eq_value_of_mem_terminalStateCandidates x candidate
    (hterminal j candidate hcandidate) z hz
  subst y
  subst z
  rcases le_total i.val j.val with hij | hji
  · have hout :=
      (checkNormalFormTerminalStateListsFast_eq_true_iff
        root x (blocks i) (blocks j) models).mp
        (hblocks i j hij) row hrow candidate hcandidate
    have hcube :
        terminalCubeCompatibleB row.value candidate.value = true :=
      (terminalCubeCompatibleB_eq_true_iff _ _).mpr hyz
    simp only [hcube, Bool.not_true,
      Bool.false_or] at hout
    exact normalFormLogicalOutcome_of_checkedOutcomeListFast
      root ⟨x, row.value, candidate.value⟩ models hout
  · have hzy : (candidate.value * row.value) ^ 3 = 1 :=
      reverse_mul_cube_eq_one_terminal row.value candidate.value hyz
    have hout :=
      (checkNormalFormTerminalStateListsFast_eq_true_iff
        root x (blocks j) (blocks i) models).mp
        (hblocks j i hji) candidate hcandidate row hrow
    have hcube :
        terminalCubeCompatibleB candidate.value row.value = true :=
      (terminalCubeCompatibleB_eq_true_iff _ _).mpr hzy
    simp only [hcube, Bool.not_true,
      Bool.false_or] at hout
    apply normalFormLogicalOutcome_of_swapYZ
      ⟨x, row.value, candidate.value⟩ models hclosed
    simpa only [swapYZ] using
      (normalFormLogicalOutcome_of_checkedOutcomeListFast
        root ⟨x, candidate.value, row.value⟩ models hout)

end

end Submission.Section7LowIndexSearch
