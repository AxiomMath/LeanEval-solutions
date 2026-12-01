module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchCore

@[expose] public section

/-! Independent outer-row certificates 0--5 for `degreeTen_normalOne_check`. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTen_normalOne_check_block_0 :
    checkNormalFormRows 0 normalTenOne (compatibleInvolutions normalTenOne)
      (normalFormRowBlock 4 0 (compatibleInvolutions normalTenOne))
      degreeTenModels = true := by rfl

theorem degreeTen_normalOne_check_block_1 :
    checkNormalFormRows 0 normalTenOne (compatibleInvolutions normalTenOne)
      (normalFormRowBlock 4 1 (compatibleInvolutions normalTenOne))
      degreeTenModels = true := by rfl

theorem degreeTen_normalOne_check_block_2 :
    checkNormalFormRows 0 normalTenOne (compatibleInvolutions normalTenOne)
      (normalFormRowBlock 4 2 (compatibleInvolutions normalTenOne))
      degreeTenModels = true := by rfl

theorem degreeTen_normalOne_check_block_3 :
    checkNormalFormRows 0 normalTenOne (compatibleInvolutions normalTenOne)
      (normalFormRowBlock 4 3 (compatibleInvolutions normalTenOne))
      degreeTenModels = true := by rfl

theorem degreeTen_normalOne_check_block_4 :
    checkNormalFormRows 0 normalTenOne (compatibleInvolutions normalTenOne)
      (normalFormRowBlock 4 4 (compatibleInvolutions normalTenOne))
      degreeTenModels = true := by rfl

theorem degreeTen_normalOne_check_block_5 :
    checkNormalFormRows 0 normalTenOne (compatibleInvolutions normalTenOne)
      (normalFormRowBlock 4 5 (compatibleInvolutions normalTenOne))
      degreeTenModels = true := by rfl

end

end Submission.Section7LowIndexSearch

