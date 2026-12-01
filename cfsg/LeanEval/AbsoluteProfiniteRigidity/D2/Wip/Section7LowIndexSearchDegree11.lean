module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchCore

@[expose] public section

/-! Certified degree-11 low-index search. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeElevenEasyNormals : List (Equiv.Perm (Fin 11)) :=
  [1]

private theorem degreeEleven_one_check :
    checkNormalForm 0 1 degreeElevenModels = true := by rfl

theorem degreeEleven_easy_search_certificate :
    checkNormalForms 0 degreeElevenEasyNormals degreeElevenModels = true := by
  rw [checkNormalForms, checkedAll_eq_all]
  simp only [degreeElevenEasyNormals, List.all_cons, List.all_nil,
    degreeEleven_one_check, Bool.true_and]

end

end Submission.Section7LowIndexSearch
