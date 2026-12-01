module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree8ModelATerminalUpper

@[expose] public section

/-! Certified degree-8 low-index search. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeEightEasyNormals : List (Equiv.Perm (Fin 8)) :=
  [1, normalEightOne]

private theorem degreeEight_one_check :
    checkNormalForm 0 1 degreeEightModels = true := by rfl

private theorem degreeEight_normalOne_check :
    checkNormalForm 0 normalEightOne degreeEightModels = true := by rfl

theorem degreeEight_easy_search_certificate :
    checkNormalForms 0 degreeEightEasyNormals degreeEightModels = true := by
  rw [checkNormalForms, checkedAll_eq_all]
  simp only [degreeEightEasyNormals, List.all_cons, List.all_nil,
    degreeEight_one_check,
    degreeEight_normalOne_check, Bool.true_and]

end

end Submission.Section7LowIndexSearch
