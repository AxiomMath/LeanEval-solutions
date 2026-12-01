module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBalancedTerminalFrontier

@[expose] public section

/-!
# Checked swap closure for the small model lists

Swapping the two involution generators preserves the presentation.  This
file certifies, with the same pointwise-checked relabelling search used by
the terminal grids, that the degree-seven and degree-nine model lists are
closed under that symmetry.  The empty degree-eleven list is immediate.
-/

namespace Submission.Section7LowIndexSearch

open Submission.Section7LowIndexModels

noncomputable section

def checkSwapYZClosedModels {n : ℕ} (root : Fin n)
    (models : List (PermTriple n)) : Bool :=
  models.all fun target =>
    hasRecordedRelabellingFast root (swapYZ target) models

theorem swapYZClosedModels_of_check {n : ℕ} (root : Fin n)
    (models : List (PermTriple n))
    (hcheck : checkSwapYZClosedModels root models = true) :
    SwapYZClosedModels models := by
  intro target htarget
  have htargetCheck :
      hasRecordedRelabellingFast root (swapYZ target) models = true := by
    exact (List.all_eq_true.mp hcheck) target htarget
  exact exists_recorded_conjugatingRelabelling_of_hasRecordedFast
    root (swapYZ target) models htargetCheck

theorem degreeSevenModels_swapYZClosed :
    SwapYZClosedModels degreeSevenModels := by
  apply swapYZClosedModels_of_check 0 degreeSevenModels
  rfl

def degreeNineSwapRelabelling : Equiv.Perm (Fin 9) where
  toFun := ![8, 6, 7, 3, 4, 5, 1, 2, 0]
  invFun := ![8, 6, 7, 3, 4, 5, 1, 2, 0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private theorem degreeNineSwapRelabelling_spec :
    IsConjugatingRelabelling degreeNineSwapRelabelling
      (swapYZ model9) model9 := by
  constructor
  · apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  constructor
  · apply Equiv.ext
    intro i
    fin_cases i <;> rfl
  · apply Equiv.ext
    intro i
    fin_cases i <;> rfl

theorem degreeNineModels_swapYZClosed :
    SwapYZClosedModels degreeNineModels := by
  intro target htarget
  simp [degreeNineModels] at htarget
  subst target
  exact ⟨model9, by simp [degreeNineModels],
    degreeNineSwapRelabelling, degreeNineSwapRelabelling_spec⟩

theorem degreeElevenModels_swapYZClosed :
    SwapYZClosedModels degreeElevenModels := by
  apply swapYZClosedModels_of_check 0 degreeElevenModels
  rfl

end

end Submission.Section7LowIndexSearch
