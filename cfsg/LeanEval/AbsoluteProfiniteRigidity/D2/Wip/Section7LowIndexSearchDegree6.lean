module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree6ModelA

@[expose] public section

/-! Certified degree-6 low-index search. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

private theorem degreeSix_one_check :
    checkNormalForm 0 1 degreeSixModels = true := by rfl

private theorem degreeSix_normalOne_check :
    checkNormalForm 0 normalSixOne degreeSixModels = true := by rfl

theorem degreeSix_search_certificate :
    checkNormalForms 0 degreeSixNormals degreeSixModels = true := by
  rw [checkNormalForms, checkedAll_eq_all]
  simp only [degreeSixNormals, List.all_cons, List.all_nil,
    degreeSix_one_check,
    degreeSix_normalOne_check,
    degreeSix_modelA_check, Bool.true_and]

end

end Submission.Section7LowIndexSearch

