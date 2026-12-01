module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexExplicitFrontier

@[expose] public section

/-! Materialized terminal frontier for normalElevenOne. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeElevenNormalOneExplicitPerm
    (values : Fin 11 → Fin 11)
    (hinvolution : ∀ i, values (values i) = i) :
    Equiv.Perm (Fin 11) where
  toFun := values
  invFun := values
  left_inv := hinvolution
  right_inv := hinvolution

def degreeElevenNormalOneFrontierBlock00 :
    List (InvolutionFrontierState 11) :=
  [
    ⟨1, [], degreeElevenNormalOneExplicitPerm ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![1, 0, 4, 3, 2, 5, 6, 7, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![1, 0, 5, 3, 4, 2, 6, 7, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![1, 0, 6, 3, 4, 5, 2, 7, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![1, 0, 7, 3, 4, 5, 6, 2, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![1, 0, 8, 3, 4, 5, 6, 7, 2, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![1, 0, 9, 3, 4, 5, 6, 7, 8, 2, 10] (by decide)⟩
  ]

theorem degreeEleven_normalOne_frontierBlock_data_0 :
    involutionFrontierStateBlock 11 8 0 normalElevenOne =
      degreeElevenNormalOneFrontierBlock00 := by
  apply frontierStateLists_eq_of_explicitSameB
  rfl

def degreeElevenNormalOneFrontierBlock01 :
    List (InvolutionFrontierState 11) :=
  [
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![1, 0, 10, 3, 4, 5, 6, 7, 8, 9, 2] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![2, 4, 0, 3, 1, 5, 6, 7, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![2, 5, 0, 3, 4, 1, 6, 7, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![2, 6, 0, 3, 4, 5, 1, 7, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![2, 7, 0, 3, 4, 5, 6, 1, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![2, 8, 0, 3, 4, 5, 6, 7, 1, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![2, 9, 0, 3, 4, 5, 6, 7, 8, 1, 10] (by decide)⟩
  ]

theorem degreeEleven_normalOne_frontierBlock_data_1 :
    involutionFrontierStateBlock 11 8 1 normalElevenOne =
      degreeElevenNormalOneFrontierBlock01 := by
  apply frontierStateLists_eq_of_explicitSameB
  rfl

def degreeElevenNormalOneFrontierBlock02 :
    List (InvolutionFrontierState 11) :=
  [
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![2, 10, 0, 3, 4, 5, 6, 7, 8, 9, 1] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![4, 2, 1, 3, 0, 5, 6, 7, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![5, 2, 1, 3, 4, 0, 6, 7, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![6, 2, 1, 3, 4, 5, 0, 7, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![7, 2, 1, 3, 4, 5, 6, 0, 8, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![8, 2, 1, 3, 4, 5, 6, 7, 0, 9, 10] (by decide)⟩,
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![9, 2, 1, 3, 4, 5, 6, 7, 8, 0, 10] (by decide)⟩
  ]

theorem degreeEleven_normalOne_frontierBlock_data_2 :
    involutionFrontierStateBlock 11 8 2 normalElevenOne =
      degreeElevenNormalOneFrontierBlock02 := by
  apply frontierStateLists_eq_of_explicitSameB
  rfl

def degreeElevenNormalOneFrontierBlock03 :
    List (InvolutionFrontierState 11) :=
  [
    ⟨3, [], degreeElevenNormalOneExplicitPerm ![10, 2, 1, 3, 4, 5, 6, 7, 8, 9, 0] (by decide)⟩
  ]

theorem degreeEleven_normalOne_frontierBlock_data_3 :
    involutionFrontierStateTail 11 8 3 normalElevenOne =
      degreeElevenNormalOneFrontierBlock03 := by
  apply frontierStateLists_eq_of_explicitSameB
  rfl

def degreeElevenNormalOneFrontierBlocks :
    Fin 4 → List (InvolutionFrontierState 11) :=
  ![
    degreeElevenNormalOneFrontierBlock00,
    degreeElevenNormalOneFrontierBlock01,
    degreeElevenNormalOneFrontierBlock02,
    degreeElevenNormalOneFrontierBlock03
  ]

theorem degreeEleven_normalOne_frontierBlocks_cover :
    (List.ofFn degreeElevenNormalOneFrontierBlocks).flatten =
      compatibleInvolutionFrontierStates 11 normalElevenOne := by
  change ([
    degreeElevenNormalOneFrontierBlock00,
    degreeElevenNormalOneFrontierBlock01,
    degreeElevenNormalOneFrontierBlock02,
    degreeElevenNormalOneFrontierBlock03
  ] : List (List (InvolutionFrontierState 11))).flatten = _
  rw [← degreeEleven_normalOne_frontierBlock_data_0,
    ← degreeEleven_normalOne_frontierBlock_data_1,
    ← degreeEleven_normalOne_frontierBlock_data_2,
    ← degreeEleven_normalOne_frontierBlock_data_3]
  simpa [List.ofFn_succ] using
    (involutionFrontierStateBlocks_append_tail 11 8 3 normalElevenOne)

theorem degreeEleven_normalOne_frontierBlocks_terminal
    (i : Fin 4) (state : InvolutionFrontierState 11)
    (hstate : state ∈ degreeElevenNormalOneFrontierBlocks i) :
    state.remaining = [] := by
  have hall : (degreeElevenNormalOneFrontierBlocks i).all
      (fun s ↦ decide (s.remaining = [])) = true := by
    fin_cases i <;> rfl
  exact of_decide_eq_true ((List.all_eq_true.mp hall) state hstate)

end

end Submission.Section7LowIndexSearch
