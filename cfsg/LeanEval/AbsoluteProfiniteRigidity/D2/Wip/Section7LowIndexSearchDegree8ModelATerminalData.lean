module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexExplicitFrontier

@[expose] public section

/-! Materialized terminal frontier for the difficult degree-eight normal form. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeEightModelAExplicitPerm
    (values : Fin 8 → Fin 8)
    (hinvolution : ∀ i, values (values i) = i) :
    Equiv.Perm (Fin 8) where
  toFun := values
  invFun := values
  left_inv := hinvolution
  right_inv := hinvolution

def degreeEightModelAFrontierBlock00 :
    List (InvolutionFrontierState 8) :=
  [
    ⟨1, [], degreeEightModelAExplicitPerm ![0, 1, 2, 3, 4, 5, 6, 7] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![0, 1, 2, 4, 3, 6, 5, 7] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![0, 1, 2, 4, 3, 7, 6, 5] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![0, 1, 2, 5, 6, 3, 4, 7] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![0, 1, 2, 5, 7, 3, 6, 4] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![0, 1, 2, 6, 5, 4, 3, 7] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![0, 1, 2, 7, 5, 4, 6, 3] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![0, 3, 4, 1, 2, 5, 6, 7] (by decide)⟩
  ]

theorem degreeEight_modelA_frontierBlock_data_0 :
    involutionFrontierStateBlock 8 8 0 model8A.x =
      degreeEightModelAFrontierBlock00 := by
  apply frontierStateLists_eq_of_explicitSameB
  rfl

def degreeEightModelAFrontierBlock01 :
    List (InvolutionFrontierState 8) :=
  [
    ⟨3, [], degreeEightModelAExplicitPerm ![0, 4, 5, 3, 1, 2, 6, 7] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![0, 5, 3, 2, 4, 1, 6, 7] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![1, 0, 6, 3, 4, 5, 2, 7] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![1, 0, 6, 4, 3, 7, 2, 5] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![1, 0, 6, 5, 7, 3, 2, 4] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![1, 0, 6, 7, 5, 4, 2, 3] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![1, 0, 7, 3, 4, 5, 6, 2] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![1, 0, 7, 4, 3, 6, 5, 2] (by decide)⟩
  ]

theorem degreeEight_modelA_frontierBlock_data_1 :
    involutionFrontierStateBlock 8 8 1 model8A.x =
      degreeEightModelAFrontierBlock01 := by
  apply frontierStateLists_eq_of_explicitSameB
  rfl

def degreeEightModelAFrontierBlock02 :
    List (InvolutionFrontierState 8) :=
  [
    ⟨5, [], degreeEightModelAExplicitPerm ![1, 0, 7, 5, 6, 3, 4, 2] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![1, 0, 7, 6, 5, 4, 3, 2] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![2, 6, 0, 3, 4, 5, 1, 7] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![2, 6, 0, 4, 3, 7, 1, 5] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![2, 6, 0, 5, 7, 3, 1, 4] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![2, 6, 0, 7, 5, 4, 1, 3] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![2, 7, 0, 3, 4, 5, 6, 1] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![2, 7, 0, 4, 3, 6, 5, 1] (by decide)⟩
  ]

theorem degreeEight_modelA_frontierBlock_data_2 :
    involutionFrontierStateBlock 8 8 2 model8A.x =
      degreeEightModelAFrontierBlock02 := by
  apply frontierStateLists_eq_of_explicitSameB
  rfl

def degreeEightModelAFrontierBlock03 :
    List (InvolutionFrontierState 8) :=
  [
    ⟨5, [], degreeEightModelAExplicitPerm ![2, 7, 0, 5, 6, 3, 4, 1] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![2, 7, 0, 6, 5, 4, 3, 1] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![3, 1, 5, 0, 4, 2, 6, 7] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![3, 4, 2, 0, 1, 5, 6, 7] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![4, 1, 3, 2, 0, 5, 6, 7] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![4, 5, 2, 3, 0, 1, 6, 7] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![5, 1, 4, 3, 2, 0, 6, 7] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![5, 3, 2, 1, 4, 0, 6, 7] (by decide)⟩
  ]

theorem degreeEight_modelA_frontierBlock_data_3 :
    involutionFrontierStateBlock 8 8 3 model8A.x =
      degreeEightModelAFrontierBlock03 := by
  apply frontierStateLists_eq_of_explicitSameB
  rfl

def degreeEightModelAFrontierBlock04 :
    List (InvolutionFrontierState 8) :=
  [
    ⟨3, [], degreeEightModelAExplicitPerm ![6, 2, 1, 3, 4, 5, 0, 7] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![6, 2, 1, 4, 3, 7, 0, 5] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![6, 2, 1, 5, 7, 3, 0, 4] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![6, 2, 1, 7, 5, 4, 0, 3] (by decide)⟩,
    ⟨3, [], degreeEightModelAExplicitPerm ![7, 2, 1, 3, 4, 5, 6, 0] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![7, 2, 1, 4, 3, 6, 5, 0] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![7, 2, 1, 5, 6, 3, 4, 0] (by decide)⟩,
    ⟨5, [], degreeEightModelAExplicitPerm ![7, 2, 1, 6, 5, 4, 3, 0] (by decide)⟩
  ]

theorem degreeEight_modelA_frontierBlock_data_4 :
    involutionFrontierStateTail 8 8 4 model8A.x =
      degreeEightModelAFrontierBlock04 := by
  apply frontierStateLists_eq_of_explicitSameB
  rfl

def degreeEightModelAFrontierBlocks :
    Fin 5 → List (InvolutionFrontierState 8) :=
  ![
    degreeEightModelAFrontierBlock00,
    degreeEightModelAFrontierBlock01,
    degreeEightModelAFrontierBlock02,
    degreeEightModelAFrontierBlock03,
    degreeEightModelAFrontierBlock04
  ]

theorem degreeEight_modelA_frontierBlocks_cover :
    (List.ofFn degreeEightModelAFrontierBlocks).flatten =
      compatibleInvolutionFrontierStates 8 model8A.x := by
  change ([
    degreeEightModelAFrontierBlock00,
    degreeEightModelAFrontierBlock01,
    degreeEightModelAFrontierBlock02,
    degreeEightModelAFrontierBlock03,
    degreeEightModelAFrontierBlock04
  ] : List (List (InvolutionFrontierState 8))).flatten = _
  rw [← degreeEight_modelA_frontierBlock_data_0,
    ← degreeEight_modelA_frontierBlock_data_1,
    ← degreeEight_modelA_frontierBlock_data_2,
    ← degreeEight_modelA_frontierBlock_data_3,
    ← degreeEight_modelA_frontierBlock_data_4]
  simpa [List.ofFn_succ] using
    (involutionFrontierStateBlocks_append_tail 8 8 4 model8A.x)

theorem degreeEight_modelA_frontierBlocks_terminal
    (i : Fin 5) (state : InvolutionFrontierState 8)
    (hstate : state ∈ degreeEightModelAFrontierBlocks i) :
    state.remaining = [] := by
  have hall : (degreeEightModelAFrontierBlocks i).all
      (fun s => decide (s.remaining = [])) = true := by
    fin_cases i <;> rfl
  exact of_decide_eq_true ((List.all_eq_true.mp hall) state hstate)

end

end Submission.Section7LowIndexSearch
