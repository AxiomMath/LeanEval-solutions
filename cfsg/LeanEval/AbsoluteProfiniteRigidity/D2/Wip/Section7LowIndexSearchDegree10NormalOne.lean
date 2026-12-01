module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalOneRows0

@[expose] public section

/-! Assembly of the independent outer-row certificates for `degreeTen_normalOne_check`. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeTen_normalOne_check_tail :
    checkNormalFormRows 0 normalTenOne (compatibleInvolutions normalTenOne)
      (normalFormRowTail 4 6 (compatibleInvolutions normalTenOne))
      degreeTenModels = true := by rfl

theorem degreeTen_normalOne_check :
    checkNormalForm 0 normalTenOne degreeTenModels = true := by
  apply checkNormalForm_eq_true_of_blocks 0 normalTenOne
    degreeTenModels 4 6
  · intro i hi
    interval_cases i
    · exact degreeTen_normalOne_check_block_0
    · exact degreeTen_normalOne_check_block_1
    · exact degreeTen_normalOne_check_block_2
    · exact degreeTen_normalOne_check_block_3
    · exact degreeTen_normalOne_check_block_4
    · exact degreeTen_normalOne_check_block_5
  · exact degreeTen_normalOne_check_tail

end

end Submission.Section7LowIndexSearch

