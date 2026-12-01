module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchCore
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ModelExplicitProofs

@[expose] public section

/-!
# Explicit recursion-safe degree-nine search blocks

The global candidate list is logically small but deep enough to exhaust the
kernel reduction stack when it is unfolded inside a two-dimensional check.
These blocks record the same involutions extensionally and prove coverage one
root branch at a time.  Every computational cell can therefore work with at
most eight explicit permutations on either axis.
-/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def perm9 (pairs : List (Fin 9 × Fin 9)) :
    Equiv.Perm (Fin 9) :=
  (pairs.reverse.map fun p => Equiv.swap p.1 p.2).prod

def degreeNineNormalTwoBlock00 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [],
   perm9 [(3, 4), (5, 6)],
   perm9 [(3, 4), (5, 7)],
   perm9 [(3, 4), (5, 8)],
   perm9 [(3, 5), (4, 6)],
   perm9 [(3, 5), (4, 7)],
   perm9 [(3, 5), (4, 8)],
   perm9 [(3, 6), (4, 5)]]

def degreeNineNormalTwoBlock01 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(3, 7), (4, 5)],
   perm9 [(3, 8), (4, 5)],
   perm9 [(1, 3), (2, 4)],
   perm9 [(1, 4), (2, 5)],
   perm9 [(1, 5), (2, 3)]]

def degreeNineNormalTwoBlock02 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 1), (2, 6)],
   perm9 [(0, 1), (2, 6), (3, 4), (5, 7)],
   perm9 [(0, 1), (2, 6), (3, 4), (5, 8)],
   perm9 [(0, 1), (2, 6), (3, 5), (4, 7)],
   perm9 [(0, 1), (2, 6), (3, 5), (4, 8)],
   perm9 [(0, 1), (2, 6), (3, 7), (4, 5)],
   perm9 [(0, 1), (2, 6), (3, 8), (4, 5)],
   perm9 [(0, 1), (2, 7)]]

def degreeNineNormalTwoBlock03 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 1), (2, 7), (3, 4), (5, 6)],
   perm9 [(0, 1), (2, 7), (3, 4), (5, 8)],
   perm9 [(0, 1), (2, 7), (3, 5), (4, 6)],
   perm9 [(0, 1), (2, 7), (3, 5), (4, 8)],
   perm9 [(0, 1), (2, 7), (3, 6), (4, 5)],
   perm9 [(0, 1), (2, 7), (3, 8), (4, 5)],
   perm9 [(0, 1), (2, 8)],
   perm9 [(0, 1), (2, 8), (3, 4), (5, 6)]]

def degreeNineNormalTwoBlock04 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 1), (2, 8), (3, 4), (5, 7)],
   perm9 [(0, 1), (2, 8), (3, 5), (4, 6)],
   perm9 [(0, 1), (2, 8), (3, 5), (4, 7)],
   perm9 [(0, 1), (2, 8), (3, 6), (4, 5)],
   perm9 [(0, 1), (2, 8), (3, 7), (4, 5)]]

def degreeNineNormalTwoBlock05 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 2), (1, 6)],
   perm9 [(0, 2), (1, 6), (3, 4), (5, 7)],
   perm9 [(0, 2), (1, 6), (3, 4), (5, 8)],
   perm9 [(0, 2), (1, 6), (3, 5), (4, 7)],
   perm9 [(0, 2), (1, 6), (3, 5), (4, 8)],
   perm9 [(0, 2), (1, 6), (3, 7), (4, 5)],
   perm9 [(0, 2), (1, 6), (3, 8), (4, 5)],
   perm9 [(0, 2), (1, 7)]]

def degreeNineNormalTwoBlock06 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 2), (1, 7), (3, 4), (5, 6)],
   perm9 [(0, 2), (1, 7), (3, 4), (5, 8)],
   perm9 [(0, 2), (1, 7), (3, 5), (4, 6)],
   perm9 [(0, 2), (1, 7), (3, 5), (4, 8)],
   perm9 [(0, 2), (1, 7), (3, 6), (4, 5)],
   perm9 [(0, 2), (1, 7), (3, 8), (4, 5)],
   perm9 [(0, 2), (1, 8)],
   perm9 [(0, 2), (1, 8), (3, 4), (5, 6)]]

def degreeNineNormalTwoBlock07 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 2), (1, 8), (3, 4), (5, 7)],
   perm9 [(0, 2), (1, 8), (3, 5), (4, 6)],
   perm9 [(0, 2), (1, 8), (3, 5), (4, 7)],
   perm9 [(0, 2), (1, 8), (3, 6), (4, 5)],
   perm9 [(0, 2), (1, 8), (3, 7), (4, 5)]]

def degreeNineNormalTwoBlock08 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 3), (2, 5)], perm9 [(0, 3), (1, 4)]]

def degreeNineNormalTwoBlock09 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 4), (2, 3)], perm9 [(0, 4), (1, 5)]]

def degreeNineNormalTwoBlock10 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 5), (2, 4)], perm9 [(0, 5), (1, 3)]]

def degreeNineNormalTwoBlock11 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 6), (1, 2)],
   perm9 [(0, 6), (1, 2), (3, 4), (5, 7)],
   perm9 [(0, 6), (1, 2), (3, 4), (5, 8)],
   perm9 [(0, 6), (1, 2), (3, 5), (4, 7)],
   perm9 [(0, 6), (1, 2), (3, 5), (4, 8)],
   perm9 [(0, 6), (1, 2), (3, 7), (4, 5)],
   perm9 [(0, 6), (1, 2), (3, 8), (4, 5)]]

def degreeNineNormalTwoBlock12 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 7), (1, 2)],
   perm9 [(0, 7), (1, 2), (3, 4), (5, 6)],
   perm9 [(0, 7), (1, 2), (3, 4), (5, 8)],
   perm9 [(0, 7), (1, 2), (3, 5), (4, 6)],
   perm9 [(0, 7), (1, 2), (3, 5), (4, 8)],
   perm9 [(0, 7), (1, 2), (3, 6), (4, 5)],
   perm9 [(0, 7), (1, 2), (3, 8), (4, 5)]]

def degreeNineNormalTwoBlock13 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 8), (1, 2)],
   perm9 [(0, 8), (1, 2), (3, 4), (5, 6)],
   perm9 [(0, 8), (1, 2), (3, 4), (5, 7)],
   perm9 [(0, 8), (1, 2), (3, 5), (4, 6)],
   perm9 [(0, 8), (1, 2), (3, 5), (4, 7)],
   perm9 [(0, 8), (1, 2), (3, 6), (4, 5)],
   perm9 [(0, 8), (1, 2), (3, 7), (4, 5)]]

def degreeNineNormalTwoBlocks : Fin 14 → List (Equiv.Perm (Fin 9)) :=
  ![degreeNineNormalTwoBlock00, degreeNineNormalTwoBlock01,
    degreeNineNormalTwoBlock02, degreeNineNormalTwoBlock03,
    degreeNineNormalTwoBlock04, degreeNineNormalTwoBlock05,
    degreeNineNormalTwoBlock06, degreeNineNormalTwoBlock07,
    degreeNineNormalTwoBlock08, degreeNineNormalTwoBlock09,
    degreeNineNormalTwoBlock10, degreeNineNormalTwoBlock11,
    degreeNineNormalTwoBlock12, degreeNineNormalTwoBlock13]

def degreeNineModelBlock00 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [],
   perm9 [(4, 6), (5, 7)],
   perm9 [(4, 7), (5, 8)],
   perm9 [(4, 8), (5, 6)],
   perm9 [(3, 6), (5, 8)],
   perm9 [(3, 6), (4, 7)],
   perm9 [(3, 7), (5, 6)],
   perm9 [(3, 7), (4, 8)]]

def degreeNineModelBlock01 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(3, 8), (5, 7)],
   perm9 [(3, 8), (4, 6)],
   perm9 [(1, 3), (2, 4)],
   perm9 [(1, 4), (2, 5)],
   perm9 [(1, 5), (2, 3)],
   perm9 [(1, 6), (2, 7)],
   perm9 [(1, 7), (2, 8)],
   perm9 [(1, 8), (2, 6)]]

def degreeNineModelBlock02 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 3), (2, 5)], perm9 [(0, 3), (1, 4)]]

def degreeNineModelBlock03 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 4), (2, 3)], perm9 [(0, 4), (1, 5)]]

def degreeNineModelBlock04 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 5), (2, 4)], perm9 [(0, 5), (1, 3)]]

def degreeNineModelBlock05 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 6), (2, 8)], perm9 [(0, 6), (1, 7)]]

def degreeNineModelBlock06 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 7), (2, 6)], perm9 [(0, 7), (1, 8)]]

def degreeNineModelBlock07 : List (Equiv.Perm (Fin 9)) :=
  [perm9 [(0, 8), (2, 7)], perm9 [(0, 8), (1, 6)]]

def degreeNineModelBlocks : Fin 8 → List (Equiv.Perm (Fin 9)) :=
  ![degreeNineModelBlock00, degreeNineModelBlock01,
    degreeNineModelBlock02, degreeNineModelBlock03,
    degreeNineModelBlock04, degreeNineModelBlock05,
    degreeNineModelBlock06, degreeNineModelBlock07]

def rootChoices9 : List (Fin 9) := (List.finRange 9).tail

def fixedRootCandidates9 (x : Equiv.Perm (Fin 9)) :
    List (Equiv.Perm (Fin 9)) :=
  compatibleInvolutionsAux x 9 rootChoices9 1

def pairedRootCandidates9 (x : Equiv.Perm (Fin 9)) (c : Fin 9) :
    List (Equiv.Perm (Fin 9)) :=
  compatibleInvolutionsAux x 9 (rootChoices9.erase c)
    (Equiv.swap 0 c * 1)

private theorem normalTwo_root_branches :
    compatibleInvolutionBranches normalNineTwo =
      [fixedRootCandidates9 normalNineTwo,
       pairedRootCandidates9 normalNineTwo 1,
       pairedRootCandidates9 normalNineTwo 2,
       pairedRootCandidates9 normalNineTwo 3,
       pairedRootCandidates9 normalNineTwo 4,
       pairedRootCandidates9 normalNineTwo 5,
       pairedRootCandidates9 normalNineTwo 6,
       pairedRootCandidates9 normalNineTwo 7,
       pairedRootCandidates9 normalNineTwo 8] := by
  rfl

private theorem model_root_branches :
    compatibleInvolutionBranches model9.x =
      [fixedRootCandidates9 model9.x,
       pairedRootCandidates9 model9.x 1,
       pairedRootCandidates9 model9.x 2,
       pairedRootCandidates9 model9.x 3,
       pairedRootCandidates9 model9.x 4,
       pairedRootCandidates9 model9.x 5,
       pairedRootCandidates9 model9.x 6,
       pairedRootCandidates9 model9.x 7,
       pairedRootCandidates9 model9.x 8] := by
  rfl

private theorem normalTwo_fixed_data :
    degreeNineNormalTwoBlock00 ++ degreeNineNormalTwoBlock01 =
      fixedRootCandidates9 normalNineTwo := by decide

private theorem normalTwo_paired_one_data_0 :
    degreeNineNormalTwoBlock02 =
      (pairedRootCandidates9 normalNineTwo 1).take 8 := by decide

private theorem normalTwo_paired_one_data_1 :
    degreeNineNormalTwoBlock03 =
      ((pairedRootCandidates9 normalNineTwo 1).drop 8).take 8 := by decide

private theorem normalTwo_paired_one_data_2 :
    degreeNineNormalTwoBlock04 =
      (pairedRootCandidates9 normalNineTwo 1).drop 16 := by decide

private theorem normalTwo_paired_one_data :
    degreeNineNormalTwoBlock02 ++ degreeNineNormalTwoBlock03 ++
      degreeNineNormalTwoBlock04 = pairedRootCandidates9 normalNineTwo 1 := by
  rw [normalTwo_paired_one_data_0, normalTwo_paired_one_data_1,
    normalTwo_paired_one_data_2]
  rw [show 16 = 8 + 8 by omega, ← List.drop_drop, List.append_assoc,
    List.take_append_drop, List.take_append_drop]

private theorem normalTwo_paired_two_data_0 :
    degreeNineNormalTwoBlock05 =
      (pairedRootCandidates9 normalNineTwo 2).take 8 := by decide

private theorem normalTwo_paired_two_data_1 :
    degreeNineNormalTwoBlock06 =
      ((pairedRootCandidates9 normalNineTwo 2).drop 8).take 8 := by decide

private theorem normalTwo_paired_two_data_2 :
    degreeNineNormalTwoBlock07 =
      (pairedRootCandidates9 normalNineTwo 2).drop 16 := by decide

private theorem normalTwo_paired_two_data :
    degreeNineNormalTwoBlock05 ++ degreeNineNormalTwoBlock06 ++
      degreeNineNormalTwoBlock07 = pairedRootCandidates9 normalNineTwo 2 := by
  rw [normalTwo_paired_two_data_0, normalTwo_paired_two_data_1,
    normalTwo_paired_two_data_2]
  rw [show 16 = 8 + 8 by omega, ← List.drop_drop, List.append_assoc,
    List.take_append_drop, List.take_append_drop]

private theorem normalTwo_paired_three_data :
    degreeNineNormalTwoBlock08 = pairedRootCandidates9 normalNineTwo 3 := by
  decide

private theorem normalTwo_paired_four_data :
    degreeNineNormalTwoBlock09 = pairedRootCandidates9 normalNineTwo 4 := by
  decide

private theorem normalTwo_paired_five_data :
    degreeNineNormalTwoBlock10 = pairedRootCandidates9 normalNineTwo 5 := by
  decide

private theorem normalTwo_paired_six_data :
    degreeNineNormalTwoBlock11 = pairedRootCandidates9 normalNineTwo 6 := by
  decide

private theorem normalTwo_paired_seven_data :
    degreeNineNormalTwoBlock12 = pairedRootCandidates9 normalNineTwo 7 := by
  decide

private theorem normalTwo_paired_eight_data :
    degreeNineNormalTwoBlock13 = pairedRootCandidates9 normalNineTwo 8 := by
  decide

private theorem normalTwo_blocks_ofFn :
    List.ofFn degreeNineNormalTwoBlocks =
      [degreeNineNormalTwoBlock00, degreeNineNormalTwoBlock01,
       degreeNineNormalTwoBlock02, degreeNineNormalTwoBlock03,
       degreeNineNormalTwoBlock04, degreeNineNormalTwoBlock05,
       degreeNineNormalTwoBlock06, degreeNineNormalTwoBlock07,
       degreeNineNormalTwoBlock08, degreeNineNormalTwoBlock09,
       degreeNineNormalTwoBlock10, degreeNineNormalTwoBlock11,
       degreeNineNormalTwoBlock12, degreeNineNormalTwoBlock13] := by
  rfl

theorem degreeNine_normalTwo_blocks_cover :
    (List.ofFn degreeNineNormalTwoBlocks).flatten =
      compatibleInvolutions normalNineTwo := by
  rw [← compatibleInvolutionBranches_flatten, normalTwo_root_branches]
  rw [normalTwo_blocks_ofFn]
  simp only [List.flatten_cons, List.flatten_nil]
  rw [← normalTwo_fixed_data, ← normalTwo_paired_one_data,
    ← normalTwo_paired_two_data, ← normalTwo_paired_three_data,
    ← normalTwo_paired_four_data, ← normalTwo_paired_five_data,
    ← normalTwo_paired_six_data, ← normalTwo_paired_seven_data,
    ← normalTwo_paired_eight_data]
  simp only [List.append_assoc]

private theorem model_fixed_data_0 :
    degreeNineModelBlock00 = (fixedRootCandidates9 model9.x).take 8 := by
  decide

private theorem model_fixed_data_1 :
    degreeNineModelBlock01 = (fixedRootCandidates9 model9.x).drop 8 := by
  exact modelFixedDropExplicitData.symm

private theorem model_fixed_data :
    degreeNineModelBlock00 ++ degreeNineModelBlock01 =
      fixedRootCandidates9 model9.x := by
  rw [model_fixed_data_0, model_fixed_data_1, List.take_append_drop]

private theorem model_paired_one_data :
    pairedRootCandidates9 model9.x 1 = [] := by decide

private theorem model_paired_two_data :
    pairedRootCandidates9 model9.x 2 = [] := by decide

private theorem model_paired_three_data :
    degreeNineModelBlock02 = pairedRootCandidates9 model9.x 3 := by decide

private theorem model_paired_four_data :
    degreeNineModelBlock03 = pairedRootCandidates9 model9.x 4 := by decide

private theorem model_paired_five_data :
    degreeNineModelBlock04 = pairedRootCandidates9 model9.x 5 := by decide

private theorem model_paired_six_data :
    degreeNineModelBlock05 = pairedRootCandidates9 model9.x 6 := by
  exact modelPairedSixExplicitData

private theorem model_paired_seven_data :
    degreeNineModelBlock06 = pairedRootCandidates9 model9.x 7 := by
  exact modelPairedSevenExplicitData

private theorem model_paired_eight_data :
    degreeNineModelBlock07 = pairedRootCandidates9 model9.x 8 := by
  exact modelPairedEightExplicitData

private theorem model_blocks_ofFn :
    List.ofFn degreeNineModelBlocks =
      [degreeNineModelBlock00, degreeNineModelBlock01,
       degreeNineModelBlock02, degreeNineModelBlock03,
       degreeNineModelBlock04, degreeNineModelBlock05,
       degreeNineModelBlock06, degreeNineModelBlock07] := by
  rfl

theorem degreeNine_model_blocks_cover :
    (List.ofFn degreeNineModelBlocks).flatten =
      compatibleInvolutions model9.x := by
  rw [← compatibleInvolutionBranches_flatten, model_root_branches]
  rw [model_blocks_ofFn]
  simp only [List.flatten_cons, List.flatten_nil]
  rw [← model_fixed_data, ← model_paired_three_data,
    ← model_paired_four_data, ← model_paired_five_data,
    ← model_paired_six_data, ← model_paired_seven_data,
    ← model_paired_eight_data, model_paired_one_data,
    model_paired_two_data]
  simp only [List.nil_append, List.append_assoc]

end

end Submission.Section7LowIndexSearch
