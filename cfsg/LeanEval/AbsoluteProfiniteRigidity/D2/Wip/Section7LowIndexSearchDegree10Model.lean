module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10ModelRows0
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10ModelRows1

@[expose] public section

/-! Assembly of the independent outer-row certificates for `degreeTen_model_check`. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTen_model_check_tail :
    checkNormalFormRows 0 model10.x (compatibleInvolutions model10.x)
      (normalFormRowTail 4 30 (compatibleInvolutions model10.x))
      degreeTenModels = true := by
  simp only [degreeTenModelCandidates_eq]
  decide +kernel

theorem degreeTen_model_check :
    checkNormalForm 0 model10.x degreeTenModels = true := by
  apply checkNormalForm_eq_true_of_blocks 0 model10.x
    degreeTenModels 4 30
  · intro i hi
    interval_cases i
    · exact degreeTen_model_check_block_0
    · exact degreeTen_model_check_block_1
    · exact degreeTen_model_check_block_2
    · exact degreeTen_model_check_block_3
    · exact degreeTen_model_check_block_4
    · exact degreeTen_model_check_block_5
    · exact degreeTen_model_check_block_6
    · exact degreeTen_model_check_block_7
    · exact degreeTen_model_check_block_8
    · exact degreeTen_model_check_block_9
    · exact degreeTen_model_check_block_10
    · exact degreeTen_model_check_block_11
    · exact degreeTen_model_check_block_12
    · exact degreeTen_model_check_block_13
    · exact degreeTen_model_check_block_14
    · exact degreeTen_model_check_block_15
    · exact degreeTen_model_check_block_16
    · exact degreeTen_model_check_block_17
    · exact degreeTen_model_check_block_18
    · exact degreeTen_model_check_block_19
    · exact degreeTen_model_check_block_20
    · exact degreeTen_model_check_block_21
    · exact degreeTen_model_check_block_22
    · exact degreeTen_model_check_block_23
    · exact degreeTen_model_check_block_24
    · exact degreeTen_model_check_block_25
    · exact degreeTen_model_check_block_26
    · exact degreeTen_model_check_block_27
    · exact degreeTen_model_check_block_28
    · exact degreeTen_model_check_block_29
  · exact degreeTen_model_check_tail

end

end Submission.Section7LowIndexSearch

