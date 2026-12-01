module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree6ModelARows0

@[expose] public section

/-! Assembly of the independent outer-row certificates for `degreeSix_modelA_check`. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeSix_modelA_check_tail :
    checkNormalFormRows 0 model6A.x (compatibleInvolutions model6A.x)
      (normalFormRowTail 2 5 (compatibleInvolutions model6A.x))
      degreeSixModels = true := by rfl

theorem degreeSix_modelA_check :
    checkNormalForm 0 model6A.x degreeSixModels = true := by
  apply checkNormalForm_eq_true_of_blocks 0 model6A.x
    degreeSixModels 2 5
  · intro i hi
    interval_cases i
    · exact degreeSix_modelA_check_block_0
    · exact degreeSix_modelA_check_block_1
    · exact degreeSix_modelA_check_block_2
    · exact degreeSix_modelA_check_block_3
    · exact degreeSix_modelA_check_block_4
  · exact degreeSix_modelA_check_tail

end

end Submission.Section7LowIndexSearch

