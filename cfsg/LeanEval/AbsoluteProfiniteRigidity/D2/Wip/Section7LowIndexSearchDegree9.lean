module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchCore

@[expose] public section

/-! Certified degree-9 low-index search. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeNineEasyNormals : List (Equiv.Perm (Fin 9)) :=
  [1]

private theorem degreeNine_one_check :
    checkNormalForm 0 1 degreeNineModels = true := by rfl

theorem degreeNine_easy_search_certificate :
    checkNormalForms 0 degreeNineEasyNormals degreeNineModels = true := by
  rw [checkNormalForms, checkedAll_eq_all]
  simp only [degreeNineEasyNormals, List.all_cons, List.all_nil,
    degreeNine_one_check, Bool.true_and]

end

end Submission.Section7LowIndexSearch
