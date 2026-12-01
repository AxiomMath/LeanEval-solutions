module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchCore

@[expose] public section

/-! Independent outer-row certificates 0--4 for `degreeSix_modelA_check`. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeSix_modelA_check_block_0 :
    checkNormalFormRows 0 model6A.x (compatibleInvolutions model6A.x)
      (normalFormRowBlock 2 0 (compatibleInvolutions model6A.x))
      degreeSixModels = true := by rfl

theorem degreeSix_modelA_check_block_1 :
    checkNormalFormRows 0 model6A.x (compatibleInvolutions model6A.x)
      (normalFormRowBlock 2 1 (compatibleInvolutions model6A.x))
      degreeSixModels = true := by rfl

theorem degreeSix_modelA_check_block_2 :
    checkNormalFormRows 0 model6A.x (compatibleInvolutions model6A.x)
      (normalFormRowBlock 2 2 (compatibleInvolutions model6A.x))
      degreeSixModels = true := by rfl

theorem degreeSix_modelA_check_block_3 :
    checkNormalFormRows 0 model6A.x (compatibleInvolutions model6A.x)
      (normalFormRowBlock 2 3 (compatibleInvolutions model6A.x))
      degreeSixModels = true := by rfl

theorem degreeSix_modelA_check_block_4 :
    checkNormalFormRows 0 model6A.x (compatibleInvolutions model6A.x)
      (normalFormRowBlock 2 4 (compatibleInvolutions model6A.x))
      degreeSixModels = true := by rfl

end

end Submission.Section7LowIndexSearch

