module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree9ExplicitData

@[expose] public section

/-! Singleton refinement of the explicit degree-nine model blocks. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeNineModelSingletonBlocks :
    Fin 28 → List (Equiv.Perm (Fin 9)) :=
  ![
    [degreeNineModelBlock00[0]!],
    [degreeNineModelBlock00[1]!],
    [degreeNineModelBlock00[2]!],
    [degreeNineModelBlock00[3]!],
    [degreeNineModelBlock00[4]!],
    [degreeNineModelBlock00[5]!],
    [degreeNineModelBlock00[6]!],
    [degreeNineModelBlock00[7]!],
    [degreeNineModelBlock01[0]!],
    [degreeNineModelBlock01[1]!],
    [degreeNineModelBlock01[2]!],
    [degreeNineModelBlock01[3]!],
    [degreeNineModelBlock01[4]!],
    [degreeNineModelBlock01[5]!],
    [degreeNineModelBlock01[6]!],
    [degreeNineModelBlock01[7]!],
    [degreeNineModelBlock02[0]!],
    [degreeNineModelBlock02[1]!],
    [degreeNineModelBlock03[0]!],
    [degreeNineModelBlock03[1]!],
    [degreeNineModelBlock04[0]!],
    [degreeNineModelBlock04[1]!],
    [degreeNineModelBlock05[0]!],
    [degreeNineModelBlock05[1]!],
    [degreeNineModelBlock06[0]!],
    [degreeNineModelBlock06[1]!],
    [degreeNineModelBlock07[0]!],
    [degreeNineModelBlock07[1]!]
  ]

theorem degreeNine_model_singletonBlocks_cover :
    (List.ofFn degreeNineModelSingletonBlocks).flatten =
      compatibleInvolutions model9.x := by
  rw [← degreeNine_model_blocks_cover]
  rfl

end

end Submission.Section7LowIndexSearch

