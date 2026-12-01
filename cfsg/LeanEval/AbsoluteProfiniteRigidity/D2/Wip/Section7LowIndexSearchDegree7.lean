module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree7ModelA

@[expose] public section

/-! Certified degree-7 low-index search. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeSevenEasyNormals : List (Equiv.Perm (Fin 7)) :=
  [1, model7A.x]

private theorem degreeSeven_one_check :
    checkNormalForm 0 1 degreeSevenModels = true := by rfl

theorem degreeSeven_easy_search_certificate :
    checkNormalForms 0 degreeSevenEasyNormals degreeSevenModels = true := by
  rw [checkNormalForms, checkedAll_eq_all]
  simp only [degreeSevenEasyNormals, List.all_cons, List.all_nil,
    degreeSeven_one_check,
    degreeSeven_modelA_check, Bool.true_and]

end

end Submission.Section7LowIndexSearch
