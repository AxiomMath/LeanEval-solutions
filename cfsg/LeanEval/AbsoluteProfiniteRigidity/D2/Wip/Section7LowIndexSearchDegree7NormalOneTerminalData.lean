module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexExplicitFrontier

@[expose] public section

/-! Materialized terminal frontier for normalSevenOne. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeSevenNormalOneExplicitPerm
    (values : Fin 7 → Fin 7)
    (hinvolution : ∀ i, values (values i) = i) :
    Equiv.Perm (Fin 7) where
  toFun := values
  invFun := values
  left_inv := hinvolution
  right_inv := hinvolution

def degreeSevenNormalOneFrontierBlock00 :
    List (InvolutionFrontierState 7) :=
  [
    ⟨1, [], degreeSevenNormalOneExplicitPerm ![0, 1, 2, 3, 4, 5, 6] (by decide)⟩,
    ⟨3, [], degreeSevenNormalOneExplicitPerm ![1, 0, 3, 2, 4, 5, 6] (by decide)⟩,
    ⟨3, [], degreeSevenNormalOneExplicitPerm ![1, 0, 4, 3, 2, 5, 6] (by decide)⟩,
    ⟨3, [], degreeSevenNormalOneExplicitPerm ![1, 0, 5, 3, 4, 2, 6] (by decide)⟩,
    ⟨3, [], degreeSevenNormalOneExplicitPerm ![1, 0, 6, 3, 4, 5, 2] (by decide)⟩,
    ⟨3, [], degreeSevenNormalOneExplicitPerm ![2, 3, 0, 1, 4, 5, 6] (by decide)⟩,
    ⟨3, [], degreeSevenNormalOneExplicitPerm ![2, 4, 0, 3, 1, 5, 6] (by decide)⟩,
    ⟨3, [], degreeSevenNormalOneExplicitPerm ![2, 5, 0, 3, 4, 1, 6] (by decide)⟩
  ]

theorem degreeSeven_normalOne_frontierBlock_data_0 :
    involutionFrontierStateBlock 7 8 0 normalSevenOne =
      degreeSevenNormalOneFrontierBlock00 := by
  apply frontierStateLists_eq_of_explicitSameB
  rfl

def degreeSevenNormalOneFrontierBlock01 :
    List (InvolutionFrontierState 7) :=
  [
    ⟨3, [], degreeSevenNormalOneExplicitPerm ![2, 6, 0, 3, 4, 5, 1] (by decide)⟩,
    ⟨3, [], degreeSevenNormalOneExplicitPerm ![3, 2, 1, 0, 4, 5, 6] (by decide)⟩,
    ⟨3, [], degreeSevenNormalOneExplicitPerm ![4, 2, 1, 3, 0, 5, 6] (by decide)⟩,
    ⟨3, [], degreeSevenNormalOneExplicitPerm ![5, 2, 1, 3, 4, 0, 6] (by decide)⟩,
    ⟨3, [], degreeSevenNormalOneExplicitPerm ![6, 2, 1, 3, 4, 5, 0] (by decide)⟩
  ]

theorem degreeSeven_normalOne_frontierBlock_data_1 :
    involutionFrontierStateTail 7 8 1 normalSevenOne =
      degreeSevenNormalOneFrontierBlock01 := by
  apply frontierStateLists_eq_of_explicitSameB
  rfl

def degreeSevenNormalOneFrontierBlocks :
    Fin 2 → List (InvolutionFrontierState 7) :=
  ![
    degreeSevenNormalOneFrontierBlock00,
    degreeSevenNormalOneFrontierBlock01
  ]

theorem degreeSeven_normalOne_frontierBlocks_cover :
    (List.ofFn degreeSevenNormalOneFrontierBlocks).flatten =
      compatibleInvolutionFrontierStates 7 normalSevenOne := by
  change ([
    degreeSevenNormalOneFrontierBlock00,
    degreeSevenNormalOneFrontierBlock01
  ] : List (List (InvolutionFrontierState 7))).flatten = _
  rw [← degreeSeven_normalOne_frontierBlock_data_0,
    ← degreeSeven_normalOne_frontierBlock_data_1]
  simpa [List.ofFn_succ] using
    (involutionFrontierStateBlocks_append_tail 7 8 1 normalSevenOne)

theorem degreeSeven_normalOne_frontierBlocks_terminal
    (i : Fin 2) (state : InvolutionFrontierState 7)
    (hstate : state ∈ degreeSevenNormalOneFrontierBlocks i) :
    state.remaining = [] := by
  have hall : (degreeSevenNormalOneFrontierBlocks i).all
      (fun s => decide (s.remaining = [])) = true := by
    fin_cases i <;> rfl
  exact of_decide_eq_true ((List.all_eq_true.mp hall) state hstate)

end

end Submission.Section7LowIndexSearch

