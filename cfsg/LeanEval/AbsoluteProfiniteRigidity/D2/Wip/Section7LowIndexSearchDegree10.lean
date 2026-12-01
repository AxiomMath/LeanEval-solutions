module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalOne
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10Model
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree10NormalTwoTerminalUpper

@[expose] public section

/-! Certified degree-10 low-index search. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeTenEasyNormals : List (Equiv.Perm (Fin 10)) :=
  [1, normalTenOne, model10.x]

private theorem degreeTen_one_check :
    checkNormalForm 0 1 degreeTenModels = true := by rfl

theorem degreeTen_easy_search_certificate :
    checkNormalForms 0 degreeTenEasyNormals degreeTenModels = true := by
  rw [checkNormalForms, checkedAll_eq_all]
  simp only [degreeTenEasyNormals, List.all_cons, List.all_nil,
    degreeTen_one_check,
    degreeTen_normalOne_check,
    degreeTen_model_check, Bool.true_and]

end

end Submission.Section7LowIndexSearch
