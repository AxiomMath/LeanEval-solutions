module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ExplicitFrontier

@[expose] public section

/-! Certified degree-12 low-index search. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeTwelveEasyNormals : List (Equiv.Perm (Fin 12)) :=
  [1]

private theorem degreeTwelve_one_check :
    checkNormalForm 0 1 degreeTwelveModels = true := by rfl

theorem degreeTwelve_easy_search_certificate :
    checkNormalForms 0 degreeTwelveEasyNormals degreeTwelveModels = true := by
  rw [checkNormalForms, checkedAll_eq_all]
  simp only [degreeTwelveEasyNormals, List.all_cons, List.all_nil,
    degreeTwelve_one_check, Bool.true_and]

end

end Submission.Section7LowIndexSearch
