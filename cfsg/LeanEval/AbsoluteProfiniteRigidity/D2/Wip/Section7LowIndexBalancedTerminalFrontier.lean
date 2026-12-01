module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexOrbitPairRelabelling

@[expose] public section

/-!
# Balanced terminal-frontier evaluation

The terminal checker uses balanced list traversal together with the shallow
orbit-pair relabelling certificates.
-/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def checkedAnyBalanced {α : Type*} (l : List α)
    (p : α → Bool) : Bool :=
  Bool.not (checkedAllBalanced l fun a => Bool.not (p a))

private theorem not_all_not_eq_any {α : Type*} (l : List α)
    (p : α → Bool) :
    Bool.not (l.all fun a => Bool.not (p a)) = l.any p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.all_cons, List.any_cons]
      cases h : p a <;> simp [h, ih]

theorem checkedAnyBalanced_eq_any {α : Type*} (l : List α)
    (p : α → Bool) :
    checkedAnyBalanced l p = l.any p := by
  rw [checkedAnyBalanced, checkedAllBalanced_eq_all,
    not_all_not_eq_any]

def hasRelabellingBalanced {n : ℕ} (root : Fin n)
    (source target : PermTriple n) : Bool :=
  checkedAnyBalanced (relabelCandidates root source target) fun f =>
    decide (IsConjugatingFunctionFast f source target)

theorem hasRelabellingBalanced_eq_fast {n : ℕ} (root : Fin n)
    (source target : PermTriple n) :
    hasRelabellingBalanced root source target =
      hasRelabellingFast root source target := by
  rw [hasRelabellingBalanced, checkedAnyBalanced_eq_any,
    hasRelabellingFast]

def hasRecordedRelabellingBalanced {n : ℕ} (root : Fin n)
    (source : PermTriple n) (models : List (PermTriple n)) : Bool :=
  checkedAnyBalanced models fun target =>
    hasRelabellingBalanced root source target

theorem hasRecordedRelabellingBalanced_eq_fast {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n)) :
    hasRecordedRelabellingBalanced root source models =
      hasRecordedRelabellingFast root source models := by
  rw [hasRecordedRelabellingBalanced, checkedAnyBalanced_eq_any,
    hasRecordedRelabellingFast]
  congr 1
  funext target
  exact hasRelabellingBalanced_eq_fast root source target

def checkedOutcomeListBalanced {n : ℕ} (root : Fin n)
    (source : PermTriple n) (models : List (PermTriple n)) : Bool :=
  checkedOutcomeListOrbitPairFast root source models

theorem normalFormLogicalOutcome_of_checkedOutcomeListBalanced {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (models : List (PermTriple n))
    (h : checkedOutcomeListBalanced root source models = true) :
    NormalFormLogicalOutcome source models := by
  rcases outcome_of_checkedOutcomeListOrbitPairFast root source models h with
    hinvariant | hrecorded
  · exact Or.inl ⟨checkedOrbit root source, hinvariant⟩
  · exact Or.inr hrecorded

theorem checkedOutcomeListBalanced_eq_orbitPairFast {n : ℕ} (root : Fin n)
    (source : PermTriple n) (models : List (PermTriple n)) :
    checkedOutcomeListBalanced root source models =
      checkedOutcomeListOrbitPairFast root source models := rfl

def checkNormalFormTerminalStateListsBalanced {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n)) : Bool :=
  checkedAllBalanced rows fun row =>
    checkedAllBalanced candidates fun candidate =>
      !terminalCubeCompatibleB row.value candidate.value ||
        checkedOutcomeListBalanced root
          ⟨x, row.value, candidate.value⟩ models

theorem checkNormalFormTerminalStateListsBalanced_eq_true_iff {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n)) :
    checkNormalFormTerminalStateListsBalanced root x rows candidates models =
        true ↔
      ∀ row ∈ rows, ∀ candidate ∈ candidates,
        (!terminalCubeCompatibleB row.value candidate.value ||
          checkedOutcomeListBalanced root
            ⟨x, row.value, candidate.value⟩ models) = true := by
  simp only [checkNormalFormTerminalStateListsBalanced,
    checkedAllBalanced_eq_all, List.all_eq_true]

theorem checkNormalFormTerminalStateListsBalanced_eq_true_of_split {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n)) (rowSplit candidateSplit : ℕ)
    (h00 : checkNormalFormTerminalStateListsBalanced root x
      (rows.take rowSplit) (candidates.take candidateSplit) models = true)
    (h01 : checkNormalFormTerminalStateListsBalanced root x
      (rows.take rowSplit) (candidates.drop candidateSplit) models = true)
    (h10 : checkNormalFormTerminalStateListsBalanced root x
      (rows.drop rowSplit) (candidates.take candidateSplit) models = true)
    (h11 : checkNormalFormTerminalStateListsBalanced root x
      (rows.drop rowSplit) (candidates.drop candidateSplit) models = true) :
    checkNormalFormTerminalStateListsBalanced root x rows candidates models =
      true := by
  rw [checkNormalFormTerminalStateListsBalanced_eq_true_iff]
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
  · exact (checkNormalFormTerminalStateListsBalanced_eq_true_iff
      root x _ _ models).mp h00 row hrowTake candidate hcandidateTake
  · exact (checkNormalFormTerminalStateListsBalanced_eq_true_iff
      root x _ _ models).mp h01 row hrowTake candidate hcandidateDrop
  · exact (checkNormalFormTerminalStateListsBalanced_eq_true_iff
      root x _ _ models).mp h10 row hrowDrop candidate hcandidateTake
  · exact (checkNormalFormTerminalStateListsBalanced_eq_true_iff
      root x _ _ models).mp h11 row hrowDrop candidate hcandidateDrop

private theorem reverse_mul_cube_eq_one_balanced {G : Type*} [Group G]
    (y z : G) (h : (y * z) ^ 3 = 1) : (z * y) ^ 3 = 1 := by
  calc
    (z * y) ^ 3 = (y⁻¹ * (y * z) * (y⁻¹)⁻¹) ^ 3 := by group
    _ = y⁻¹ * (y * z) ^ 3 * (y⁻¹)⁻¹ := conj_pow
    _ = 1 := by rw [h]; simp

theorem normalFormLogicalOutcome_of_balancedTerminalFrontierUpperBlockGrid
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
      checkNormalFormTerminalStateListsBalanced root x (blocks i) (blocks j)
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
      (checkNormalFormTerminalStateListsBalanced_eq_true_iff
        root x (blocks i) (blocks j) models).mp
        (hblocks i j hij) row hrow candidate hcandidate
    have hcube :
        terminalCubeCompatibleB row.value candidate.value = true :=
      (terminalCubeCompatibleB_eq_true_iff _ _).mpr hyz
    simp only [hcube, Bool.not_true, Bool.false_or] at hout
    exact normalFormLogicalOutcome_of_checkedOutcomeListBalanced
      root ⟨x, row.value, candidate.value⟩ models hout
  · have hzy : (candidate.value * row.value) ^ 3 = 1 :=
      reverse_mul_cube_eq_one_balanced row.value candidate.value hyz
    have hout :=
      (checkNormalFormTerminalStateListsBalanced_eq_true_iff
        root x (blocks j) (blocks i) models).mp
        (hblocks j i hji) candidate hcandidate row hrow
    have hcube :
        terminalCubeCompatibleB candidate.value row.value = true :=
      (terminalCubeCompatibleB_eq_true_iff _ _).mpr hzy
    simp only [hcube, Bool.not_true, Bool.false_or] at hout
    apply normalFormLogicalOutcome_of_swapYZ
      ⟨x, row.value, candidate.value⟩ models hclosed
    simpa only [swapYZ] using
      (normalFormLogicalOutcome_of_checkedOutcomeListBalanced
        root ⟨x, candidate.value, row.value⟩ models hout)

end

end Submission.Section7LowIndexSearch
