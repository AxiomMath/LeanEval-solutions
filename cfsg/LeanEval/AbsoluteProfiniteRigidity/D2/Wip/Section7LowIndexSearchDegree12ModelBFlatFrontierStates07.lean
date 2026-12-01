module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates07

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelBFlatFrontierState448 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (5, 7), (3, 9), (2, 4), (1, 8), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState448_eq_flat :
    degreeTwelveModelBFrontierState448 = degreeTwelveModelBFlatFrontierState448 := by
  unfold degreeTwelveModelBFrontierState448 degreeTwelveModelBFlatFrontierState448
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState449 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (4, 9), (3, 7), (2, 5), (1, 8), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState449_eq_flat :
    degreeTwelveModelBFrontierState449 = degreeTwelveModelBFlatFrontierState449 := by
  unfold degreeTwelveModelBFrontierState449 degreeTwelveModelBFlatFrontierState449
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState450 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 9), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState450_eq_flat :
    degreeTwelveModelBFrontierState450 = degreeTwelveModelBFlatFrontierState450 := by
  unfold degreeTwelveModelBFrontierState450 degreeTwelveModelBFlatFrontierState450
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState451 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (1, 9), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState451_eq_flat :
    degreeTwelveModelBFrontierState451 = degreeTwelveModelBFlatFrontierState451 := by
  unfold degreeTwelveModelBFrontierState451 degreeTwelveModelBFlatFrontierState451
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState452 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (1, 9), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState452_eq_flat :
    degreeTwelveModelBFrontierState452 = degreeTwelveModelBFlatFrontierState452 := by
  unfold degreeTwelveModelBFrontierState452 degreeTwelveModelBFlatFrontierState452
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState453 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (1, 9), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState453_eq_flat :
    degreeTwelveModelBFrontierState453 = degreeTwelveModelBFlatFrontierState453 := by
  unfold degreeTwelveModelBFrontierState453 degreeTwelveModelBFlatFrontierState453
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState454 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6), (1, 9), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState454_eq_flat :
    degreeTwelveModelBFrontierState454 = degreeTwelveModelBFlatFrontierState454 := by
  unfold degreeTwelveModelBFrontierState454 degreeTwelveModelBFlatFrontierState454
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState455 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6), (1, 9), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState455_eq_flat :
    degreeTwelveModelBFrontierState455 = degreeTwelveModelBFlatFrontierState455 := by
  unfold degreeTwelveModelBFrontierState455 degreeTwelveModelBFlatFrontierState455
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState456 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7), (1, 9), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState456_eq_flat :
    degreeTwelveModelBFrontierState456 = degreeTwelveModelBFlatFrontierState456 := by
  unfold degreeTwelveModelBFrontierState456 degreeTwelveModelBFlatFrontierState456
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState457 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7), (1, 9), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState457_eq_flat :
    degreeTwelveModelBFrontierState457 = degreeTwelveModelBFlatFrontierState457 := by
  unfold degreeTwelveModelBFrontierState457 degreeTwelveModelBFlatFrontierState457
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState458 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8), (1, 9), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState458_eq_flat :
    degreeTwelveModelBFrontierState458 = degreeTwelveModelBFlatFrontierState458 := by
  unfold degreeTwelveModelBFrontierState458 degreeTwelveModelBFlatFrontierState458
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState459 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8), (1, 9), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState459_eq_flat :
    degreeTwelveModelBFrontierState459 = degreeTwelveModelBFlatFrontierState459 := by
  unfold degreeTwelveModelBFrontierState459 degreeTwelveModelBFlatFrontierState459
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
