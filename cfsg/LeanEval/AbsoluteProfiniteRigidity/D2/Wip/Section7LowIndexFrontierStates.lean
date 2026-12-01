module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchCore

@[expose] public section

/-!
# State-addressed frontiers for the degree-twelve search

At depth eight, retaining the recursive search state is cheaper than either
flattening its candidate list or recovering it through a late list index.
This file records those states, proves that their candidate lists cover the
original search exactly, and supplies a shallow two-state checker.
-/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

structure InvolutionFrontierState (n : ℕ) where
  fuel : ℕ
  remaining : List (Fin n)
  value : Equiv.Perm (Fin n)

def InvolutionFrontierState.candidates {n : ℕ}
    (x : Equiv.Perm (Fin n)) (s : InvolutionFrontierState n) :
    List (Equiv.Perm (Fin n)) :=
  compatibleInvolutionsAux x s.fuel s.remaining s.value

def compatibleInvolutionFrontierStatesAux {n : ℕ}
    (x : Equiv.Perm (Fin n)) :
    ℕ → ℕ → List (Fin n) → Equiv.Perm (Fin n) →
      List (InvolutionFrontierState n)
  | 0, fuel, remaining, b => [⟨fuel, remaining, b⟩]
  | _ + 1, 0, _, _ => []
  | depth + 1, fuel + 1, remaining, b =>
      if partialCubeCompatibleB x b remaining = true then
        match remaining with
        | [] => [⟨fuel + 1, [], b⟩]
        | a :: rest =>
            compatibleInvolutionFrontierStatesAux x depth fuel rest b ++
              rest.flatMap fun c =>
                compatibleInvolutionFrontierStatesAux x depth fuel
                  (rest.erase c) (Equiv.swap a c * b)
      else []

theorem compatibleInvolutionFrontierStatesAux_flatMap {n : ℕ}
    (x : Equiv.Perm (Fin n)) (depth fuel : ℕ)
    (remaining : List (Fin n)) (b : Equiv.Perm (Fin n)) :
    (compatibleInvolutionFrontierStatesAux x depth fuel remaining b).flatMap
        (InvolutionFrontierState.candidates x) =
      compatibleInvolutionsAux x fuel remaining b := by
  induction depth generalizing fuel remaining b with
  | zero =>
      simp [compatibleInvolutionFrontierStatesAux,
        InvolutionFrontierState.candidates]
  | succ depth ih =>
      cases fuel with
      | zero => rfl
      | succ fuel =>
          by_cases hpartial :
              partialCubeCompatibleB x b remaining = true
          · rw [compatibleInvolutionFrontierStatesAux.eq_def,
              compatibleInvolutionsAux.eq_def, Nat.add_one]
            simp only
            rw [if_pos hpartial, if_pos hpartial]
            cases remaining with
            | nil =>
                simp [InvolutionFrontierState.candidates,
                  compatibleInvolutionsAux, hpartial]
            | cons a rest =>
                rw [List.flatMap_append, ih]
                congr 1
                have hchoices : ∀ choices : List (Fin n),
                    (choices.flatMap fun c =>
                      compatibleInvolutionFrontierStatesAux x depth fuel
                        (rest.erase c) (Equiv.swap a c * b)).flatMap
                          (InvolutionFrontierState.candidates x) =
                    choices.flatMap fun c =>
                      compatibleInvolutionsAux x fuel (rest.erase c)
                        (Equiv.swap a c * b) := by
                  intro choices
                  induction choices with
                  | nil => rfl
                  | cons c choices ihchoices =>
                      simp only [List.flatMap_cons, List.flatMap_append]
                      rw [ih, ihchoices]
                exact hchoices rest
          · rw [compatibleInvolutionFrontierStatesAux.eq_def,
              compatibleInvolutionsAux.eq_def, Nat.add_one]
            simp only
            rw [if_neg hpartial, if_neg hpartial]
            rfl

def compatibleInvolutionFrontierStates {n : ℕ} (depth : ℕ)
    (x : Equiv.Perm (Fin n)) : List (InvolutionFrontierState n) :=
  compatibleInvolutionFrontierStatesAux x depth
    ((List.finRange n).length + 1) (List.finRange n) 1

theorem compatibleInvolutionFrontierStates_flatMap {n : ℕ}
    (depth : ℕ) (x : Equiv.Perm (Fin n)) :
    (compatibleInvolutionFrontierStates depth x).flatMap
        (InvolutionFrontierState.candidates x) =
      compatibleInvolutions x := by
  exact compatibleInvolutionFrontierStatesAux_flatMap x depth
    ((List.finRange n).length + 1) (List.finRange n) 1

/-- Shallow checking of a single pair of retained frontier states. -/
def checkNormalFormFrontierStatePairFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (row candidate : InvolutionFrontierState n)
    (models : List (PermTriple n)) : Bool :=
  checkedCompatibleInvolutionsFoldAux x (fun y =>
    checkedCompatibleInvolutionsFoldAux x (fun z =>
      !decide ((y * z) ^ 3 = 1) ||
        checkedOutcomeFast root ⟨x, y, z⟩ models)
      true candidate.fuel candidate.remaining candidate.value)
    true row.fuel row.remaining row.value

theorem checkNormalFormFrontierStatePairFast_eq {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (row candidate : InvolutionFrontierState n)
    (models : List (PermTriple n)) :
    checkNormalFormFrontierStatePairFast root x row candidate models =
      checkNormalFormRowsFast root x (candidate.candidates x)
        (row.candidates x) models := by
  simp only [checkNormalFormFrontierStatePairFast,
    checkNormalFormRowsFast, checkedCompatibleInvolutionsFoldAux_eq,
    InvolutionFrontierState.candidates, checkedAllTail_eq_all,
    Bool.true_and]

def involutionFrontierStateBlock {n : ℕ}
    (depth blockSize block : ℕ) (x : Equiv.Perm (Fin n)) :
    List (InvolutionFrontierState n) :=
  ((compatibleInvolutionFrontierStates depth x).drop
    (block * blockSize)).take blockSize

def involutionFrontierStateTail {n : ℕ}
    (depth blockSize blockCount : ℕ) (x : Equiv.Perm (Fin n)) :
    List (InvolutionFrontierState n) :=
  (compatibleInvolutionFrontierStates depth x).drop
    (blockCount * blockSize)

/-- Consecutive retained-state blocks followed by their residual tail
reassemble the complete frontier. -/
theorem involutionFrontierStateBlocks_append_tail {n : ℕ}
    (depth blockSize blockCount : ℕ) (x : Equiv.Perm (Fin n)) :
    (List.ofFn fun i : Fin blockCount =>
      involutionFrontierStateBlock depth blockSize i x).flatten ++
        involutionFrontierStateTail depth blockSize blockCount x =
      compatibleInvolutionFrontierStates depth x := by
  simp only [involutionFrontierStateBlock, involutionFrontierStateTail]
  induction blockCount with
  | zero => simp
  | succ blockCount ih =>
      rw [List.ofFn_succ_last, List.flatten_append,
        List.flatten_singleton]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [List.append_assoc]
      have hsplit :
          ((compatibleInvolutionFrontierStates depth x).drop
              (blockCount * blockSize)).take blockSize ++
            (compatibleInvolutionFrontierStates depth x).drop
              (blockCount.succ * blockSize) =
            (compatibleInvolutionFrontierStates depth x).drop
              (blockCount * blockSize) := by
        rw [Nat.succ_mul, ← List.drop_drop,
          List.take_append_drop]
      rw [hsplit]
      exact ih

/-- One retained row state against a bounded block of retained candidate
states. -/
def checkNormalFormRowStateAgainstCandidateStateBlockFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (row : InvolutionFrontierState n)
    (depth blockSize block : ℕ) (models : List (PermTriple n)) : Bool :=
  checkedAllBalanced (involutionFrontierStateBlock depth blockSize block x)
    fun candidate =>
      checkNormalFormFrontierStatePairFast root x row candidate models

/-- Balanced checking of two explicit lists of retained recursive states. -/
def checkNormalFormFrontierStateListsFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n)) : Bool :=
  checkedAllBalanced rows fun row =>
    checkedAllBalanced candidates fun candidate =>
      checkNormalFormFrontierStatePairFast root x row candidate models

theorem checkNormalFormFrontierStateListsFast_eq_true_iff {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n)) :
    checkNormalFormFrontierStateListsFast root x rows candidates models = true ↔
      ∀ row ∈ rows, ∀ candidate ∈ candidates,
        checkNormalFormFrontierStatePairFast root x row candidate models = true := by
  simp only [checkNormalFormFrontierStateListsFast,
    checkedAllBalanced_eq_all, List.all_eq_true]

/-- Passing every pair of retained states passes the flattened normal-form
checker.  This proof deliberately uses membership in the two `flatMap`s:
the order in which state pairs are evaluated need not agree with the order
of their individual candidates. -/
theorem checkNormalFormRowsFast_eq_true_of_frontierStateLists {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n))
    (hstates :
      checkNormalFormFrontierStateListsFast root x rows candidates models =
        true) :
    checkNormalFormRowsFast root x
        (candidates.flatMap (InvolutionFrontierState.candidates x))
        (rows.flatMap (InvolutionFrontierState.candidates x)) models = true := by
  rw [checkNormalFormRowsFast, checkedAllTail_eq_all, List.all_eq_true]
  intro y hy
  rw [checkedAllTail_eq_all, List.all_eq_true]
  intro z hz
  rcases List.mem_flatMap.mp hy with ⟨row, hrow, hy⟩
  rcases List.mem_flatMap.mp hz with ⟨candidate, hcandidate, hz⟩
  have hpairs :=
    (checkNormalFormFrontierStateListsFast_eq_true_iff
      root x rows candidates models).mp hstates
      row hrow candidate hcandidate
  simp only [checkNormalFormFrontierStatePairFast_eq,
    checkNormalFormRowsFast, checkedAllTail_eq_all,
    List.all_eq_true] at hpairs
  exact hpairs y hy z hz

/-- A complete retained frontier on each axis is enough for the original
fast normal-form checker.  The two depths may be chosen independently. -/
theorem checkNormalFormFast_eq_true_of_frontierStates {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n)) (rowDepth candidateDepth : ℕ)
    (hstates : checkNormalFormFrontierStateListsFast root x
      (compatibleInvolutionFrontierStates rowDepth x)
      (compatibleInvolutionFrontierStates candidateDepth x)
      models = true) :
    checkNormalFormFast root x models = true := by
  change checkNormalFormRowsFast root x (compatibleInvolutions x)
    (compatibleInvolutions x) models = true
  have hflat := checkNormalFormRowsFast_eq_true_of_frontierStateLists
    root x (compatibleInvolutionFrontierStates rowDepth x)
      (compatibleInvolutionFrontierStates candidateDepth x) models hstates
  simpa only [compatibleInvolutionFrontierStates_flatMap] using hflat

/-- A rectangular pair of bounded frontier-state blocks. -/
def checkNormalFormFrontierStateBlockPairFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rowDepth rowBlockSize rowBlock : ℕ)
    (candidateDepth candidateBlockSize candidateBlock : ℕ)
    (models : List (PermTriple n)) : Bool :=
  checkNormalFormFrontierStateListsFast root x
    (involutionFrontierStateBlock rowDepth rowBlockSize rowBlock x)
    (involutionFrontierStateBlock candidateDepth candidateBlockSize
      candidateBlock x) models

/-- A regular row block paired with the candidate-axis tail. -/
def checkNormalFormFrontierStateBlockCandidateTailFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rowDepth rowBlockSize rowBlock : ℕ)
    (candidateDepth candidateBlockSize candidateBlockCount : ℕ)
    (models : List (PermTriple n)) : Bool :=
  checkNormalFormFrontierStateListsFast root x
    (involutionFrontierStateBlock rowDepth rowBlockSize rowBlock x)
    (involutionFrontierStateTail candidateDepth candidateBlockSize
      candidateBlockCount x) models

/-- The row-axis tail paired with a regular candidate block. -/
def checkNormalFormFrontierStateTailCandidateBlockFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rowDepth rowBlockSize rowBlockCount : ℕ)
    (candidateDepth candidateBlockSize candidateBlock : ℕ)
    (models : List (PermTriple n)) : Bool :=
  checkNormalFormFrontierStateListsFast root x
    (involutionFrontierStateTail rowDepth rowBlockSize rowBlockCount x)
    (involutionFrontierStateBlock candidateDepth candidateBlockSize
      candidateBlock x) models

/-- The corner made from both frontier-state tails. -/
def checkNormalFormFrontierStateTailPairFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rowDepth rowBlockSize rowBlockCount : ℕ)
    (candidateDepth candidateBlockSize candidateBlockCount : ℕ)
    (models : List (PermTriple n)) : Bool :=
  checkNormalFormFrontierStateListsFast root x
    (involutionFrontierStateTail rowDepth rowBlockSize rowBlockCount x)
    (involutionFrontierStateTail candidateDepth candidateBlockSize
      candidateBlockCount x) models

private theorem frontierStateBlock_eq_drop_take {α : Type*}
    (blockSize block : ℕ) (states : List α) :
    normalFormRowBlock blockSize block states =
      (states.drop (block * blockSize)).take blockSize := by
  simp only [normalFormRowBlock, Array.toList_extract,
    List.toList_toArray, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left]

private theorem frontierStateTail_eq_drop {α : Type*}
    (blockSize blockCount : ℕ) (states : List α) :
    normalFormRowTail blockSize blockCount states =
      states.drop (blockCount * blockSize) := by
  rw [normalFormRowTail, ← List.toArray_drop]

private theorem checkNormalFormFrontierStateListsFast_eq_true_of_row_take_drop
    {n : ℕ} (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n)) (cut : ℕ)
    (htake : checkNormalFormFrontierStateListsFast root x
      (rows.take cut) candidates models = true)
    (hdrop : checkNormalFormFrontierStateListsFast root x
      (rows.drop cut) candidates models = true) :
    checkNormalFormFrontierStateListsFast root x rows candidates models =
      true := by
  rw [checkNormalFormFrontierStateListsFast_eq_true_iff] at htake hdrop ⊢
  intro row hrow candidate hcandidate
  have hsplit : row ∈ rows.take cut ∨ row ∈ rows.drop cut := by
    rw [← List.mem_append]
    simpa only [List.take_append_drop] using hrow
  rcases hsplit with htakeRow | hdropRow
  · exact htake row htakeRow candidate hcandidate
  · exact hdrop row hdropRow candidate hcandidate

private theorem checkNormalFormFrontierStateListsFast_eq_true_of_candidate_take_drop
    {n : ℕ} (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n)) (cut : ℕ)
    (htake : checkNormalFormFrontierStateListsFast root x rows
      (candidates.take cut) models = true)
    (hdrop : checkNormalFormFrontierStateListsFast root x rows
      (candidates.drop cut) models = true) :
    checkNormalFormFrontierStateListsFast root x rows candidates models =
      true := by
  rw [checkNormalFormFrontierStateListsFast_eq_true_iff] at htake hdrop ⊢
  intro row hrow candidate hcandidate
  have hsplit :
      candidate ∈ candidates.take cut ∨ candidate ∈ candidates.drop cut := by
    rw [← List.mem_append]
    simpa only [List.take_append_drop] using hcandidate
  rcases hsplit with htakeCandidate | hdropCandidate
  · exact htake row hrow candidate htakeCandidate
  · exact hdrop row hrow candidate hdropCandidate

private theorem checkNormalFormFrontierStateListsFast_eq_true_of_row_blocks
    {n : ℕ} (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n)) (blockSize blockCount : ℕ)
    (hblocks : ∀ i, i < blockCount →
      checkNormalFormFrontierStateListsFast root x
        (normalFormRowBlock blockSize i rows) candidates models = true)
    (htail : checkNormalFormFrontierStateListsFast root x
      (normalFormRowTail blockSize blockCount rows) candidates models = true) :
    checkNormalFormFrontierStateListsFast root x rows candidates models =
      true := by
  induction blockCount generalizing rows with
  | zero =>
      simpa only [frontierStateTail_eq_drop, Nat.zero_mul,
        List.drop_zero] using htail
  | succ blockCount ih =>
      apply checkNormalFormFrontierStateListsFast_eq_true_of_row_take_drop
        root x rows candidates models blockSize
      · simpa only [frontierStateBlock_eq_drop_take, Nat.zero_mul,
          List.drop_zero] using
          hblocks 0 (Nat.zero_lt_succ blockCount)
      · apply ih
        · intro i hi
          simpa only [frontierStateBlock_eq_drop_take, List.drop_drop,
            Nat.succ_mul, Nat.add_comm] using
            hblocks i.succ (Nat.succ_lt_succ hi)
        · simpa only [frontierStateTail_eq_drop, List.drop_drop,
            Nat.succ_mul, Nat.add_comm] using htail

private theorem checkNormalFormFrontierStateListsFast_eq_true_of_candidate_blocks
    {n : ℕ} (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n)) (blockSize blockCount : ℕ)
    (hblocks : ∀ i, i < blockCount →
      checkNormalFormFrontierStateListsFast root x rows
        (normalFormRowBlock blockSize i candidates) models = true)
    (htail : checkNormalFormFrontierStateListsFast root x rows
      (normalFormRowTail blockSize blockCount candidates) models = true) :
    checkNormalFormFrontierStateListsFast root x rows candidates models =
      true := by
  induction blockCount generalizing candidates with
  | zero =>
      simpa only [frontierStateTail_eq_drop, Nat.zero_mul,
        List.drop_zero] using htail
  | succ blockCount ih =>
      apply
        checkNormalFormFrontierStateListsFast_eq_true_of_candidate_take_drop
          root x rows candidates models blockSize
      · simpa only [frontierStateBlock_eq_drop_take, Nat.zero_mul,
          List.drop_zero] using
          hblocks 0 (Nat.zero_lt_succ blockCount)
      · apply ih
        · intro i hi
          simpa only [frontierStateBlock_eq_drop_take, List.drop_drop,
            Nat.succ_mul, Nat.add_comm] using
            hblocks i.succ (Nat.succ_lt_succ hi)
        · simpa only [frontierStateTail_eq_drop, List.drop_drop,
            Nat.succ_mul, Nat.add_comm] using htail

/-- Reassemble a Boolean matrix from rectangular blocks and its three tail
regions.  This theorem is independent of how the state lists were built. -/
theorem checkNormalFormFrontierStateListsFast_eq_true_of_blocks {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rows candidates : List (InvolutionFrontierState n))
    (models : List (PermTriple n))
    (rowBlockSize rowBlockCount candidateBlockSize candidateBlockCount : ℕ)
    (hblocks : ∀ i, i < rowBlockCount → ∀ j, j < candidateBlockCount →
      checkNormalFormFrontierStateListsFast root x
        (normalFormRowBlock rowBlockSize i rows)
        (normalFormRowBlock candidateBlockSize j candidates) models = true)
    (hcandidateTails : ∀ i, i < rowBlockCount →
      checkNormalFormFrontierStateListsFast root x
        (normalFormRowBlock rowBlockSize i rows)
        (normalFormRowTail candidateBlockSize candidateBlockCount candidates)
        models = true)
    (hrowTailBlocks : ∀ j, j < candidateBlockCount →
      checkNormalFormFrontierStateListsFast root x
        (normalFormRowTail rowBlockSize rowBlockCount rows)
        (normalFormRowBlock candidateBlockSize j candidates) models = true)
    (htailPair : checkNormalFormFrontierStateListsFast root x
      (normalFormRowTail rowBlockSize rowBlockCount rows)
      (normalFormRowTail candidateBlockSize candidateBlockCount candidates)
      models = true) :
    checkNormalFormFrontierStateListsFast root x rows candidates models =
      true := by
  apply checkNormalFormFrontierStateListsFast_eq_true_of_row_blocks
    root x rows candidates models rowBlockSize rowBlockCount
  · intro i hi
    apply checkNormalFormFrontierStateListsFast_eq_true_of_candidate_blocks
      root x (normalFormRowBlock rowBlockSize i rows) candidates models
        candidateBlockSize candidateBlockCount
    · exact hblocks i hi
    · exact hcandidateTails i hi
  · apply checkNormalFormFrontierStateListsFast_eq_true_of_candidate_blocks
      root x (normalFormRowTail rowBlockSize rowBlockCount rows) candidates
        models candidateBlockSize candidateBlockCount
    · exact hrowTailBlocks
    · exact htailPair

/-- Reassemble independently certified depth-indexed frontier-state blocks
and conclude the complete fast normal-form computation. -/
theorem checkNormalFormFast_eq_true_of_frontierStateBlocks {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n))
    (rowDepth rowBlockSize rowBlockCount : ℕ)
    (candidateDepth candidateBlockSize candidateBlockCount : ℕ)
    (hblocks : ∀ i, i < rowBlockCount → ∀ j, j < candidateBlockCount →
      checkNormalFormFrontierStateBlockPairFast root x
        rowDepth rowBlockSize i candidateDepth candidateBlockSize j models =
          true)
    (hcandidateTails : ∀ i, i < rowBlockCount →
      checkNormalFormFrontierStateBlockCandidateTailFast root x
        rowDepth rowBlockSize i candidateDepth candidateBlockSize
          candidateBlockCount models = true)
    (hrowTailBlocks : ∀ j, j < candidateBlockCount →
      checkNormalFormFrontierStateTailCandidateBlockFast root x
        rowDepth rowBlockSize rowBlockCount candidateDepth candidateBlockSize j
          models = true)
    (htailPair : checkNormalFormFrontierStateTailPairFast root x
      rowDepth rowBlockSize rowBlockCount candidateDepth candidateBlockSize
        candidateBlockCount models = true) :
    checkNormalFormFast root x models = true := by
  apply checkNormalFormFast_eq_true_of_frontierStates
    root x models rowDepth candidateDepth
  apply checkNormalFormFrontierStateListsFast_eq_true_of_blocks
    root x (compatibleInvolutionFrontierStates rowDepth x)
      (compatibleInvolutionFrontierStates candidateDepth x) models
      rowBlockSize rowBlockCount candidateBlockSize candidateBlockCount
  · intro i hi j hj
    simpa only [checkNormalFormFrontierStateBlockPairFast,
      involutionFrontierStateBlock, frontierStateBlock_eq_drop_take] using
        hblocks i hi j hj
  · intro i hi
    simpa only [checkNormalFormFrontierStateBlockCandidateTailFast,
      involutionFrontierStateBlock, involutionFrontierStateTail,
      frontierStateBlock_eq_drop_take, frontierStateTail_eq_drop] using
        hcandidateTails i hi
  · intro j hj
    simpa only [checkNormalFormFrontierStateTailCandidateBlockFast,
      involutionFrontierStateBlock, involutionFrontierStateTail,
      frontierStateBlock_eq_drop_take, frontierStateTail_eq_drop] using
        hrowTailBlocks j hj
  · simpa only [checkNormalFormFrontierStateTailPairFast,
      involutionFrontierStateTail, frontierStateTail_eq_drop] using htailPair

end

end Submission.Section7LowIndexSearch
