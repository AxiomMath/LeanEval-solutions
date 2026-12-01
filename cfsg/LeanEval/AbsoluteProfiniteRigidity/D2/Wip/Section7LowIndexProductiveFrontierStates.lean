module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexFrontierStates

@[expose] public section

/-!
# Productive retained frontiers

States whose residual recursive search is empty contribute nothing to the
flattened candidate list.  Removing them before rectangular blocking reduces
the degree-twelve grids while preserving the complete search exactly.
-/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def productiveInvolutionFrontierStates {n : ℕ} (depth : ℕ)
    (x : Equiv.Perm (Fin n)) : List (InvolutionFrontierState n) :=
  (compatibleInvolutionFrontierStates depth x).filter fun state =>
    !(state.candidates x).isEmpty

theorem productiveInvolutionFrontierStates_flatMap {n : ℕ}
    (depth : ℕ) (x : Equiv.Perm (Fin n)) :
    (productiveInvolutionFrontierStates depth x).flatMap
        (InvolutionFrontierState.candidates x) =
      compatibleInvolutions x := by
  rw [productiveInvolutionFrontierStates, List.flatMap_def]
  calc
    (List.map (InvolutionFrontierState.candidates x)
        (List.filter (fun state => !(state.candidates x).isEmpty)
          (compatibleInvolutionFrontierStates depth x))).flatten =
      (List.filter (fun candidates => !candidates.isEmpty)
        (List.map (InvolutionFrontierState.candidates x)
          (compatibleInvolutionFrontierStates depth x))).flatten := by
        simp only [List.filter_map, Function.comp_def]
    _ = (List.map (InvolutionFrontierState.candidates x)
        (compatibleInvolutionFrontierStates depth x)).flatten :=
      List.flatten_filter_not_isEmpty
    _ = compatibleInvolutions x := by
      rw [← List.flatMap_def,
        compatibleInvolutionFrontierStates_flatMap]

def productiveInvolutionFrontierStateBlock {n : ℕ}
    (depth blockSize block : ℕ) (x : Equiv.Perm (Fin n)) :
    List (InvolutionFrontierState n) :=
  normalFormRowBlock blockSize block
    (productiveInvolutionFrontierStates depth x)

def productiveInvolutionFrontierStateTail {n : ℕ}
    (depth blockSize blockCount : ℕ) (x : Equiv.Perm (Fin n)) :
    List (InvolutionFrontierState n) :=
  normalFormRowTail blockSize blockCount
    (productiveInvolutionFrontierStates depth x)

def checkNormalFormProductiveFrontierStateBlockPairFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rowDepth rowBlockSize rowBlock : ℕ)
    (candidateDepth candidateBlockSize candidateBlock : ℕ)
    (models : List (PermTriple n)) : Bool :=
  checkNormalFormFrontierStateListsFast root x
    (productiveInvolutionFrontierStateBlock
      rowDepth rowBlockSize rowBlock x)
    (productiveInvolutionFrontierStateBlock
      candidateDepth candidateBlockSize candidateBlock x) models

def checkNormalFormProductiveFrontierStateBlockCandidateTailFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rowDepth rowBlockSize rowBlock : ℕ)
    (candidateDepth candidateBlockSize candidateBlockCount : ℕ)
    (models : List (PermTriple n)) : Bool :=
  checkNormalFormFrontierStateListsFast root x
    (productiveInvolutionFrontierStateBlock
      rowDepth rowBlockSize rowBlock x)
    (productiveInvolutionFrontierStateTail
      candidateDepth candidateBlockSize candidateBlockCount x) models

def checkNormalFormProductiveFrontierStateTailCandidateBlockFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rowDepth rowBlockSize rowBlockCount : ℕ)
    (candidateDepth candidateBlockSize candidateBlock : ℕ)
    (models : List (PermTriple n)) : Bool :=
  checkNormalFormFrontierStateListsFast root x
    (productiveInvolutionFrontierStateTail
      rowDepth rowBlockSize rowBlockCount x)
    (productiveInvolutionFrontierStateBlock
      candidateDepth candidateBlockSize candidateBlock x) models

def checkNormalFormProductiveFrontierStateTailPairFast {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (rowDepth rowBlockSize rowBlockCount : ℕ)
    (candidateDepth candidateBlockSize candidateBlockCount : ℕ)
    (models : List (PermTriple n)) : Bool :=
  checkNormalFormFrontierStateListsFast root x
    (productiveInvolutionFrontierStateTail
      rowDepth rowBlockSize rowBlockCount x)
    (productiveInvolutionFrontierStateTail
      candidateDepth candidateBlockSize candidateBlockCount x) models

theorem checkNormalFormFast_eq_true_of_productiveFrontierStates {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n)) (rowDepth candidateDepth : ℕ)
    (hstates : checkNormalFormFrontierStateListsFast root x
      (productiveInvolutionFrontierStates rowDepth x)
      (productiveInvolutionFrontierStates candidateDepth x) models = true) :
    checkNormalFormFast root x models = true := by
  change checkNormalFormRowsFast root x (compatibleInvolutions x)
    (compatibleInvolutions x) models = true
  have hflat := checkNormalFormRowsFast_eq_true_of_frontierStateLists
    root x (productiveInvolutionFrontierStates rowDepth x)
      (productiveInvolutionFrontierStates candidateDepth x) models hstates
  simpa only [productiveInvolutionFrontierStates_flatMap] using hflat

theorem checkNormalFormFast_eq_true_of_productiveFrontierStateBlocks {n : ℕ}
    (root : Fin n) (x : Equiv.Perm (Fin n))
    (models : List (PermTriple n))
    (rowDepth rowBlockSize rowBlockCount : ℕ)
    (candidateDepth candidateBlockSize candidateBlockCount : ℕ)
    (hblocks : ∀ i, i < rowBlockCount → ∀ j, j < candidateBlockCount →
      checkNormalFormProductiveFrontierStateBlockPairFast root x
        rowDepth rowBlockSize i candidateDepth candidateBlockSize j models =
          true)
    (hcandidateTails : ∀ i, i < rowBlockCount →
      checkNormalFormProductiveFrontierStateBlockCandidateTailFast root x
        rowDepth rowBlockSize i candidateDepth candidateBlockSize
          candidateBlockCount models = true)
    (hrowTailBlocks : ∀ j, j < candidateBlockCount →
      checkNormalFormProductiveFrontierStateTailCandidateBlockFast root x
        rowDepth rowBlockSize rowBlockCount candidateDepth candidateBlockSize j
          models = true)
    (htailPair : checkNormalFormProductiveFrontierStateTailPairFast root x
      rowDepth rowBlockSize rowBlockCount candidateDepth candidateBlockSize
        candidateBlockCount models = true) :
    checkNormalFormFast root x models = true := by
  apply checkNormalFormFast_eq_true_of_productiveFrontierStates
    root x models rowDepth candidateDepth
  apply checkNormalFormFrontierStateListsFast_eq_true_of_blocks
    root x (productiveInvolutionFrontierStates rowDepth x)
      (productiveInvolutionFrontierStates candidateDepth x) models
      rowBlockSize rowBlockCount candidateBlockSize candidateBlockCount
  · exact hblocks
  · exact hcandidateTails
  · exact hrowTailBlocks
  · exact htailPair

end

end Submission.Section7LowIndexSearch
