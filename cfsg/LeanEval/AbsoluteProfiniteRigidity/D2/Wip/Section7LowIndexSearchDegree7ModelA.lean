module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree7ModelARows0

@[expose] public section

/-! Assembly of the independent outer-row certificates for `degreeSeven_modelA_check`. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeSeven_modelA_check_tail :
    checkNormalFormRows 0 model7A.x (compatibleInvolutions model7A.x)
      (normalFormRowTail 2 8 (compatibleInvolutions model7A.x))
      degreeSevenModels = true := by rfl

theorem degreeSeven_modelA_check :
    checkNormalForm 0 model7A.x degreeSevenModels = true := by
  apply checkNormalForm_eq_true_of_blocks 0 model7A.x
    degreeSevenModels 2 8
  · intro i hi
    interval_cases i
    · exact degreeSeven_modelA_check_block_0
    · exact degreeSeven_modelA_check_block_1
    · exact degreeSeven_modelA_check_block_2
    · exact degreeSeven_modelA_check_block_3
    · exact degreeSeven_modelA_check_block_4
    · exact degreeSeven_modelA_check_block_5
    · exact degreeSeven_modelA_check_block_6
    · exact degreeSeven_modelA_check_block_7
  · exact degreeSeven_modelA_check_tail

end

end Submission.Section7LowIndexSearch

