module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCycleCentralizerRelabelling

@[expose] public section

/-!
# Explicit degree-twelve centralizer certificates

The two difficult normalized generators have cycle types `3^3 1^3` and
`3^4`.  Their centralizers are small wreath products, enumerated here in a
balanced form to keep every kernel-reduction branch below the recursion
limit.
-/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def fourBlockPermutations : List (Fin 4 → Fin 4) :=
  [![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1],
   ![0, 3, 1, 2], ![0, 3, 2, 1], ![1, 0, 2, 3], ![1, 0, 3, 2],
   ![1, 2, 0, 3], ![1, 2, 3, 0], ![1, 3, 0, 2], ![1, 3, 2, 0],
   ![2, 0, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 3], ![2, 1, 3, 0],
   ![2, 3, 0, 1], ![2, 3, 1, 0], ![3, 0, 1, 2], ![3, 0, 2, 1],
   ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]]

def fourBlockPhases : List (Fin 4 → Fin 3) :=
  (List.finRange 3).flatMap fun a =>
    (List.finRange 3).flatMap fun b =>
      (List.finRange 3).flatMap fun c =>
        (List.finRange 3).map fun d => ![a, b, c, d]

def degreeTwelveACentralizerFunction
    (blockPermutation phase fixedPermutation : Fin 3 → Fin 3) :
    Fin 12 → Fin 12 := fun i =>
  if h : i.val < 9 then
    let block : Fin 3 := ⟨i.val / 3, by omega⟩
    let position : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩
    ⟨3 * (blockPermutation block).val +
      (finThreeAdd position (phase block)).val, by omega⟩
  else
    let fixed : Fin 3 := ⟨i.val - 9, by omega⟩
    ⟨9 + (fixedPermutation fixed).val, by omega⟩

def degreeTwelveBCentralizerFunction
    (blockPermutation : Fin 4 → Fin 4)
    (phase : Fin 4 → Fin 3) : Fin 12 → Fin 12 := fun i =>
  let block : Fin 4 := ⟨i.val / 3, by omega⟩
  let position : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩
  ⟨3 * (blockPermutation block).val +
    (finThreeAdd position (phase block)).val, by omega⟩

def hasDegreeTwelveACentralizerRelabellingFast
    (source : PermTriple 12) : Bool :=
  checkedAnyOrbitPairBalanced threeBlockPermutations fun blockPermutation =>
    checkedAnyOrbitPairBalanced threeBlockPhases fun phase =>
      checkedAnyOrbitPairBalanced threeBlockPermutations fun fixedPermutation =>
        decide (IsConjugatingFunctionScreened
          (degreeTwelveACentralizerFunction
            blockPermutation phase fixedPermutation) source model12A)

theorem exists_conjugatingRelabelling_of_hasDegreeTwelveACentralizerFast
    (source : PermTriple 12)
    (h : hasDegreeTwelveACentralizerRelabellingFast source = true) :
    ∃ e : Equiv.Perm (Fin 12),
      IsConjugatingRelabelling e source model12A := by
  rw [hasDegreeTwelveACentralizerRelabellingFast,
    checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true] at h
  rcases h with ⟨blockPermutation, _, h⟩
  rw [checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true] at h
  rcases h with ⟨phase, _, h⟩
  rw [checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true] at h
  rcases h with ⟨fixedPermutation, _, hf⟩
  exact conjugatingRelabelling_of_conjugatingFunctionFast
    (degreeTwelveACentralizerFunction
      blockPermutation phase fixedPermutation) source model12A
    (of_decide_eq_true hf).2.2

def degreeTwelveFourCycleModels : List (PermTriple 12) :=
  [model12B, model12C, model12D, model12E, model12F, model12G]

def hasDegreeTwelveBCentralizerRelabellingFast
    (source target : PermTriple 12) : Bool :=
  checkedAnyOrbitPairBalanced fourBlockPermutations fun blockPermutation =>
    checkedAnyOrbitPairBalanced fourBlockPhases fun phase =>
      decide (IsConjugatingFunctionScreened
        (degreeTwelveBCentralizerFunction blockPermutation phase)
        source target)

theorem exists_conjugatingRelabelling_of_hasDegreeTwelveBCentralizerFast
    (source target : PermTriple 12)
    (h : hasDegreeTwelveBCentralizerRelabellingFast source target = true) :
    ∃ e : Equiv.Perm (Fin 12),
      IsConjugatingRelabelling e source target := by
  rw [hasDegreeTwelveBCentralizerRelabellingFast,
    checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true] at h
  rcases h with ⟨blockPermutation, _, h⟩
  rw [checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true] at h
  rcases h with ⟨phase, _, hf⟩
  exact conjugatingRelabelling_of_conjugatingFunctionFast
    (degreeTwelveBCentralizerFunction blockPermutation phase) source target
    (of_decide_eq_true hf).2.2

def rootTwoStepOrbitList {n : ℕ} (root : Fin n)
    (source : PermTriple n) : List (Fin n) :=
  expandOrbitList source (expandOrbitList source [root])

def checkedRootTwoStepOrbitInvariant {n : ℕ} (root : Fin n)
    (source : PermTriple n) : Bool :=
  checkedListInvariant source (rootTwoStepOrbitList root source)

theorem isProperInvariant_rootTwoStepOrbit_of_checked {n : ℕ}
    (root : Fin n) (source : PermTriple n)
    (h : checkedRootTwoStepOrbitInvariant root source = true) :
    IsProperInvariant source
      (rootTwoStepOrbitList root source).toFinset := by
  exact isProperInvariant_toFinset_of_checkedListInvariant source
    (rootTwoStepOrbitList root source) h

def degreeTwelveInitialCycleList : List (Fin 12) := [0, 1, 2]

def checkedDegreeTwelveInitialCycleInvariant
    (source : PermTriple 12) : Bool :=
  checkedListInvariant source degreeTwelveInitialCycleList

theorem isProperInvariant_degreeTwelveInitialCycle_of_checked
    (source : PermTriple 12)
    (h : checkedDegreeTwelveInitialCycleInvariant source = true) :
    IsProperInvariant source degreeTwelveInitialCycleList.toFinset := by
  exact isProperInvariant_toFinset_of_checkedListInvariant source
    degreeTwelveInitialCycleList h

def checkedOutcomeDegreeTwelveA (root : Fin 12)
    (source : PermTriple 12) : Bool :=
  checkedDegreeTwelveInitialCycleInvariant source ||
    (checkedRootXCycleInvariant root source ||
      (checkedRootTwoStepOrbitInvariant root source ||
        (checkedRootShallowOrbitInvariant root source ||
          hasDegreeTwelveACentralizerRelabellingFast source)))

theorem normalFormLogicalOutcome_of_checkedOutcomeDegreeTwelveA
    (root : Fin 12) (source : PermTriple 12)
    (h : checkedOutcomeDegreeTwelveA root source = true) :
    NormalFormLogicalOutcome source degreeTwelveModels := by
  rw [checkedOutcomeDegreeTwelveA, Bool.or_eq_true] at h
  rcases h with hinvariant | h
  · exact Or.inl ⟨degreeTwelveInitialCycleList.toFinset,
      isProperInvariant_degreeTwelveInitialCycle_of_checked source hinvariant⟩
  · rw [Bool.or_eq_true] at h
    rcases h with hinvariant | hrecorded
    · exact Or.inl ⟨rootXCycleSet root source,
        isProperInvariant_rootXCycleSet_of_checked root source hinvariant⟩
    · rw [Bool.or_eq_true] at hrecorded
      rcases hrecorded with hinvariant | hrecorded
      · exact Or.inl ⟨(rootTwoStepOrbitList root source).toFinset,
          isProperInvariant_rootTwoStepOrbit_of_checked root source hinvariant⟩
      · rw [Bool.or_eq_true] at hrecorded
        rcases hrecorded with hinvariant | hrecorded
        · exact Or.inl ⟨(rootShallowOrbitList root source).toFinset,
            isProperInvariant_rootShallowOrbit_of_checked root source hinvariant⟩
        · exact Or.inr ⟨model12A, by simp [degreeTwelveModels],
            exists_conjugatingRelabelling_of_hasDegreeTwelveACentralizerFast
              source hrecorded⟩

def checkedOutcomeDegreeTwelveB (root : Fin 12)
    (source : PermTriple 12) : Bool :=
  checkedDegreeTwelveInitialCycleInvariant source ||
    (checkedRootXCycleInvariant root source ||
      (checkedRootTwoStepOrbitInvariant root source ||
        (checkedRootShallowOrbitInvariant root source ||
          checkedAnyOrbitPairBalanced degreeTwelveFourCycleModels fun target =>
            hasDegreeTwelveBCentralizerRelabellingFast source target)))

theorem normalFormLogicalOutcome_of_checkedOutcomeDegreeTwelveB
    (root : Fin 12) (source : PermTriple 12)
    (h : checkedOutcomeDegreeTwelveB root source = true) :
    NormalFormLogicalOutcome source degreeTwelveModels := by
  rw [checkedOutcomeDegreeTwelveB, Bool.or_eq_true] at h
  rcases h with hinvariant | h
  · exact Or.inl ⟨degreeTwelveInitialCycleList.toFinset,
      isProperInvariant_degreeTwelveInitialCycle_of_checked source hinvariant⟩
  · rw [Bool.or_eq_true] at h
    rcases h with hinvariant | hrecorded
    · exact Or.inl ⟨rootXCycleSet root source,
        isProperInvariant_rootXCycleSet_of_checked root source hinvariant⟩
    · rw [Bool.or_eq_true] at hrecorded
      rcases hrecorded with hinvariant | hrecorded
      · exact Or.inl ⟨(rootTwoStepOrbitList root source).toFinset,
          isProperInvariant_rootTwoStepOrbit_of_checked root source hinvariant⟩
      · rw [Bool.or_eq_true] at hrecorded
        rcases hrecorded with hinvariant | hrecorded
        · exact Or.inl ⟨(rootShallowOrbitList root source).toFinset,
            isProperInvariant_rootShallowOrbit_of_checked root source hinvariant⟩
        · rw [checkedAnyOrbitPairBalanced_eq_any, List.any_eq_true] at hrecorded
          rcases hrecorded with ⟨target, htarget, htargetcheck⟩
          refine Or.inr ⟨target, ?_,
            exists_conjugatingRelabelling_of_hasDegreeTwelveBCentralizerFast
              source target htargetcheck⟩
          change target ∈ [model12A, model12B, model12C, model12D,
            model12E, model12F, model12G]
          change target ∈ [model12B, model12C, model12D,
            model12E, model12F, model12G] at htarget
          exact List.mem_cons_of_mem model12A htarget

def checkNormalFormTerminalStatesExplicitOutcome
    (x : Equiv.Perm (Fin 12))
    (outcome : PermTriple 12 → Bool)
    (rows candidates : List (InvolutionFrontierState 12)) : Bool :=
  checkedAllBalanced rows fun row =>
    checkedAllBalanced candidates fun candidate =>
      checkedDegreeTwelveInitialCycleInvariant
          ⟨x, row.value, candidate.value⟩ ||
        (!terminalCubeCompatibleB row.value candidate.value ||
          outcome ⟨x, row.value, candidate.value⟩)

theorem checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff
    (x : Equiv.Perm (Fin 12))
    (outcome : PermTriple 12 → Bool)
    (rows candidates : List (InvolutionFrontierState 12)) :
    checkNormalFormTerminalStatesExplicitOutcome
        x outcome rows candidates = true ↔
      ∀ row ∈ rows, ∀ candidate ∈ candidates,
        (checkedDegreeTwelveInitialCycleInvariant
            ⟨x, row.value, candidate.value⟩ ||
          (!terminalCubeCompatibleB row.value candidate.value ||
            outcome ⟨x, row.value, candidate.value⟩)) = true := by
  simp only [checkNormalFormTerminalStatesExplicitOutcome,
    checkedAllBalanced_eq_all, List.all_eq_true]

theorem checkNormalFormTerminalStatesExplicitOutcome_eq_true_of_split
    (x : Equiv.Perm (Fin 12))
    (outcome : PermTriple 12 → Bool)
    (rows candidates : List (InvolutionFrontierState 12))
    (rowSplit candidateSplit : ℕ)
    (h00 : checkNormalFormTerminalStatesExplicitOutcome x outcome
      (rows.take rowSplit) (candidates.take candidateSplit) = true)
    (h01 : checkNormalFormTerminalStatesExplicitOutcome x outcome
      (rows.take rowSplit) (candidates.drop candidateSplit) = true)
    (h10 : checkNormalFormTerminalStatesExplicitOutcome x outcome
      (rows.drop rowSplit) (candidates.take candidateSplit) = true)
    (h11 : checkNormalFormTerminalStatesExplicitOutcome x outcome
      (rows.drop rowSplit) (candidates.drop candidateSplit) = true) :
    checkNormalFormTerminalStatesExplicitOutcome x outcome rows candidates =
      true := by
  rw [checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff]
  intro row hrow candidate hcandidate
  have hrow' : row ∈ rows.take rowSplit ∨ row ∈ rows.drop rowSplit := by
    rw [← List.mem_append, List.take_append_drop]
    exact hrow
  have hcandidate' : candidate ∈ candidates.take candidateSplit ∨
      candidate ∈ candidates.drop candidateSplit := by
    rw [← List.mem_append, List.take_append_drop]
    exact hcandidate
  rcases hrow' with hrowTake | hrowDrop <;>
    rcases hcandidate' with hcandidateTake | hcandidateDrop
  · exact (checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff
      x outcome _ _).mp h00 row hrowTake candidate hcandidateTake
  · exact (checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff
      x outcome _ _).mp h01 row hrowTake candidate hcandidateDrop
  · exact (checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff
      x outcome _ _).mp h10 row hrowDrop candidate hcandidateTake
  · exact (checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff
      x outcome _ _).mp h11 row hrowDrop candidate hcandidateDrop

private theorem reverse_mul_cube_eq_one_degreeTwelve {G : Type*} [Group G]
    (y z : G) (h : (y * z) ^ 3 = 1) : (z * y) ^ 3 = 1 := by
  calc
    (z * y) ^ 3 = (y⁻¹ * (y * z) * (y⁻¹)⁻¹) ^ 3 := by group
    _ = y⁻¹ * (y * z) ^ 3 * (y⁻¹)⁻¹ := conj_pow
    _ = 1 := by rw [h]; simp

theorem normalFormLogicalOutcome_of_terminalExplicitOutcomeUpperBlockGrid
    (x : Equiv.Perm (Fin 12))
    (models : List (PermTriple 12))
    (hclosed : SwapYZClosedModels models)
    (states : List (InvolutionFrontierState 12))
    (blockCount : ℕ)
    (blocks : Fin blockCount → List (InvolutionFrontierState 12))
    (hcover : (List.ofFn blocks).flatten = states)
    (hterminal : ∀ i : Fin blockCount, ∀ state ∈ blocks i,
      state.remaining = [])
    (outcome : PermTriple 12 → Bool)
    (hsound : ∀ source, outcome source = true →
      NormalFormLogicalOutcome source models)
    (hblocks : ∀ i j : Fin blockCount, i.val ≤ j.val →
      checkNormalFormTerminalStatesExplicitOutcome x outcome
        (blocks i) (blocks j) = true)
    (y z : Equiv.Perm (Fin 12))
    (hy : y ∈ states.flatMap (InvolutionFrontierState.candidates x))
    (hz : z ∈ states.flatMap (InvolutionFrontierState.candidates x))
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨x, y, z⟩ models := by
  rcases List.mem_flatMap.mp hy with ⟨row, hrow, hy⟩
  rcases List.mem_flatMap.mp hz with ⟨candidate, hcandidate, hz⟩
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
      (checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff
        x outcome (blocks i) (blocks j)).mp
        (hblocks i j hij) row hrow candidate hcandidate
    have hcube :
        terminalCubeCompatibleB row.value candidate.value = true :=
      (terminalCubeCompatibleB_eq_true_iff _ _).mpr hyz
    simp only [hcube, Bool.not_true, Bool.false_or] at hout
    rw [Bool.or_eq_true] at hout
    rcases hout with hquick | houtcome
    · exact Or.inl ⟨degreeTwelveInitialCycleList.toFinset,
        isProperInvariant_degreeTwelveInitialCycle_of_checked
          ⟨x, row.value, candidate.value⟩ hquick⟩
    · exact hsound ⟨x, row.value, candidate.value⟩ houtcome
  · have hzy : (candidate.value * row.value) ^ 3 = 1 :=
      reverse_mul_cube_eq_one_degreeTwelve row.value candidate.value hyz
    have hout :=
      (checkNormalFormTerminalStatesExplicitOutcome_eq_true_iff
        x outcome (blocks j) (blocks i)).mp
        (hblocks j i hji) candidate hcandidate row hrow
    have hcube :
        terminalCubeCompatibleB candidate.value row.value = true :=
      (terminalCubeCompatibleB_eq_true_iff _ _).mpr hzy
    simp only [hcube, Bool.not_true, Bool.false_or] at hout
    rw [Bool.or_eq_true] at hout
    rcases hout with hquick | houtcome
    · apply normalFormLogicalOutcome_of_swapYZ
        ⟨x, row.value, candidate.value⟩ models hclosed
      simpa only [swapYZ] using
        (show NormalFormLogicalOutcome
            ⟨x, candidate.value, row.value⟩ models from
          Or.inl ⟨degreeTwelveInitialCycleList.toFinset,
            isProperInvariant_degreeTwelveInitialCycle_of_checked
              ⟨x, candidate.value, row.value⟩ hquick⟩)
    · apply normalFormLogicalOutcome_of_swapYZ
        ⟨x, row.value, candidate.value⟩ models hclosed
      simpa only [swapYZ] using
        (hsound ⟨x, candidate.value, row.value⟩ houtcome)

end

end Submission.Section7LowIndexSearch
