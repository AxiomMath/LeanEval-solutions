module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexExplicitFrontier

@[expose] public section

/-! Materialized terminal frontier for normalNineOne. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeNineNormalOneExplicitPerm
    (values : Fin 9 → Fin 9)
    (hinvolution : ∀ i, values (values i) = i) :
    Equiv.Perm (Fin 9) where
  toFun := values
  invFun := values
  left_inv := hinvolution
  right_inv := hinvolution

def degreeNineNormalOneFrontierBlock00 :
    List (InvolutionFrontierState 9) :=
  [
    ⟨1, [], degreeNineNormalOneExplicitPerm ![0, 1, 2, 3, 4, 5, 6, 7, 8] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![1, 0, 3, 2, 4, 5, 6, 7, 8] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![1, 0, 4, 3, 2, 5, 6, 7, 8] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![1, 0, 5, 3, 4, 2, 6, 7, 8] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![1, 0, 6, 3, 4, 5, 2, 7, 8] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![1, 0, 7, 3, 4, 5, 6, 2, 8] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![1, 0, 8, 3, 4, 5, 6, 7, 2] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![2, 3, 0, 1, 4, 5, 6, 7, 8] (by decide)⟩
  ]

theorem degreeNine_normalOne_frontierBlock_data_0 :
    involutionFrontierStateBlock 9 8 0 normalNineOne =
      degreeNineNormalOneFrontierBlock00 := by
  apply frontierStateLists_eq_of_explicitSameB
  rfl

def degreeNineNormalOneFrontierBlock01 :
    List (InvolutionFrontierState 9) :=
  [
    ⟨3, [], degreeNineNormalOneExplicitPerm ![2, 4, 0, 3, 1, 5, 6, 7, 8] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![2, 5, 0, 3, 4, 1, 6, 7, 8] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![2, 6, 0, 3, 4, 5, 1, 7, 8] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![2, 7, 0, 3, 4, 5, 6, 1, 8] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![2, 8, 0, 3, 4, 5, 6, 7, 1] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![3, 2, 1, 0, 4, 5, 6, 7, 8] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![4, 2, 1, 3, 0, 5, 6, 7, 8] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![5, 2, 1, 3, 4, 0, 6, 7, 8] (by decide)⟩
  ]

theorem degreeNine_normalOne_frontierBlock_data_1 :
    involutionFrontierStateBlock 9 8 1 normalNineOne =
      degreeNineNormalOneFrontierBlock01 := by
  apply frontierStateLists_eq_of_explicitSameB
  rfl

def degreeNineNormalOneFrontierBlock02 :
    List (InvolutionFrontierState 9) :=
  [
    ⟨3, [], degreeNineNormalOneExplicitPerm ![6, 2, 1, 3, 4, 5, 0, 7, 8] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![7, 2, 1, 3, 4, 5, 6, 0, 8] (by decide)⟩,
    ⟨3, [], degreeNineNormalOneExplicitPerm ![8, 2, 1, 3, 4, 5, 6, 7, 0] (by decide)⟩
  ]

theorem degreeNine_normalOne_frontierBlock_data_2 :
    involutionFrontierStateTail 9 8 2 normalNineOne =
      degreeNineNormalOneFrontierBlock02 := by
  apply frontierStateLists_eq_of_explicitSameB
  rfl

def degreeNineNormalOneFrontierBlocks :
    Fin 3 → List (InvolutionFrontierState 9) :=
  ![
    degreeNineNormalOneFrontierBlock00,
    degreeNineNormalOneFrontierBlock01,
    degreeNineNormalOneFrontierBlock02
  ]

theorem degreeNine_normalOne_frontierBlocks_cover :
    (List.ofFn degreeNineNormalOneFrontierBlocks).flatten =
      compatibleInvolutionFrontierStates 9 normalNineOne := by
  change ([
    degreeNineNormalOneFrontierBlock00,
    degreeNineNormalOneFrontierBlock01,
    degreeNineNormalOneFrontierBlock02
  ] : List (List (InvolutionFrontierState 9))).flatten = _
  rw [← degreeNine_normalOne_frontierBlock_data_0,
    ← degreeNine_normalOne_frontierBlock_data_1,
    ← degreeNine_normalOne_frontierBlock_data_2]
  simpa [List.ofFn_succ] using
    (involutionFrontierStateBlocks_append_tail 9 8 2 normalNineOne)

theorem degreeNine_normalOne_frontierBlocks_terminal
    (i : Fin 3) (state : InvolutionFrontierState 9)
    (hstate : state ∈ degreeNineNormalOneFrontierBlocks i) :
    state.remaining = [] := by
  have hall : (degreeNineNormalOneFrontierBlocks i).all
      (fun s => decide (s.remaining = [])) = true := by
    fin_cases i <;> rfl
  exact of_decide_eq_true ((List.all_eq_true.mp hall) state hstate)

end

end Submission.Section7LowIndexSearch

