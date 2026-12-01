module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates00

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelBFlatFrontierState000 : InvolutionFrontierState 12 :=
  ⟨1, [], degreeTwelveFirstMatchEquiv [] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState000_eq_flat :
    degreeTwelveModelBFrontierState000 = degreeTwelveModelBFlatFrontierState000 := by
  unfold degreeTwelveModelBFrontierState000 degreeTwelveModelBFlatFrontierState000
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState001 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(8, 10), (7, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState001_eq_flat :
    degreeTwelveModelBFrontierState001 = degreeTwelveModelBFlatFrontierState001 := by
  unfold degreeTwelveModelBFrontierState001 degreeTwelveModelBFlatFrontierState001
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState002 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(8, 11), (7, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState002_eq_flat :
    degreeTwelveModelBFrontierState002 = degreeTwelveModelBFlatFrontierState002 := by
  unfold degreeTwelveModelBFrontierState002 degreeTwelveModelBFlatFrontierState002
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState003 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(8, 9), (7, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState003_eq_flat :
    degreeTwelveModelBFrontierState003 = degreeTwelveModelBFlatFrontierState003 := by
  unfold degreeTwelveModelBFrontierState003 degreeTwelveModelBFlatFrontierState003
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState004 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState004_eq_flat :
    degreeTwelveModelBFrontierState004 = degreeTwelveModelBFlatFrontierState004 := by
  unfold degreeTwelveModelBFrontierState004 degreeTwelveModelBFlatFrontierState004
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState005 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState005_eq_flat :
    degreeTwelveModelBFrontierState005 = degreeTwelveModelBFlatFrontierState005 := by
  unfold degreeTwelveModelBFrontierState005 degreeTwelveModelBFlatFrontierState005
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState006 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState006_eq_flat :
    degreeTwelveModelBFrontierState006 = degreeTwelveModelBFlatFrontierState006 := by
  unfold degreeTwelveModelBFrontierState006 degreeTwelveModelBFlatFrontierState006
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState007 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState007_eq_flat :
    degreeTwelveModelBFrontierState007 = degreeTwelveModelBFlatFrontierState007 := by
  unfold degreeTwelveModelBFrontierState007 degreeTwelveModelBFlatFrontierState007
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState008 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState008_eq_flat :
    degreeTwelveModelBFrontierState008 = degreeTwelveModelBFlatFrontierState008 := by
  unfold degreeTwelveModelBFrontierState008 degreeTwelveModelBFlatFrontierState008
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState009 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState009_eq_flat :
    degreeTwelveModelBFrontierState009 = degreeTwelveModelBFlatFrontierState009 := by
  unfold degreeTwelveModelBFrontierState009 degreeTwelveModelBFlatFrontierState009
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState010 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState010_eq_flat :
    degreeTwelveModelBFrontierState010 = degreeTwelveModelBFlatFrontierState010 := by
  unfold degreeTwelveModelBFrontierState010 degreeTwelveModelBFlatFrontierState010
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState011 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState011_eq_flat :
    degreeTwelveModelBFrontierState011 = degreeTwelveModelBFlatFrontierState011 := by
  unfold degreeTwelveModelBFrontierState011 degreeTwelveModelBFlatFrontierState011
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState012 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState012_eq_flat :
    degreeTwelveModelBFrontierState012 = degreeTwelveModelBFlatFrontierState012 := by
  unfold degreeTwelveModelBFrontierState012 degreeTwelveModelBFlatFrontierState012
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState013 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 10), (4, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState013_eq_flat :
    degreeTwelveModelBFrontierState013 = degreeTwelveModelBFlatFrontierState013 := by
  unfold degreeTwelveModelBFrontierState013 degreeTwelveModelBFlatFrontierState013
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState014 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 11), (4, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState014_eq_flat :
    degreeTwelveModelBFrontierState014 = degreeTwelveModelBFlatFrontierState014 := by
  unfold degreeTwelveModelBFrontierState014 degreeTwelveModelBFlatFrontierState014
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState015 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 9), (4, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState015_eq_flat :
    degreeTwelveModelBFrontierState015 = degreeTwelveModelBFlatFrontierState015 := by
  unfold degreeTwelveModelBFrontierState015 degreeTwelveModelBFlatFrontierState015
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState016 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState016_eq_flat :
    degreeTwelveModelBFrontierState016 = degreeTwelveModelBFlatFrontierState016 := by
  unfold degreeTwelveModelBFrontierState016 degreeTwelveModelBFlatFrontierState016
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState017 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState017_eq_flat :
    degreeTwelveModelBFrontierState017 = degreeTwelveModelBFlatFrontierState017 := by
  unfold degreeTwelveModelBFrontierState017 degreeTwelveModelBFlatFrontierState017
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState018 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState018_eq_flat :
    degreeTwelveModelBFrontierState018 = degreeTwelveModelBFlatFrontierState018 := by
  unfold degreeTwelveModelBFrontierState018 degreeTwelveModelBFlatFrontierState018
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState019 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState019_eq_flat :
    degreeTwelveModelBFrontierState019 = degreeTwelveModelBFlatFrontierState019 := by
  unfold degreeTwelveModelBFrontierState019 degreeTwelveModelBFlatFrontierState019
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState020 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState020_eq_flat :
    degreeTwelveModelBFrontierState020 = degreeTwelveModelBFlatFrontierState020 := by
  unfold degreeTwelveModelBFrontierState020 degreeTwelveModelBFlatFrontierState020
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState021 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState021_eq_flat :
    degreeTwelveModelBFrontierState021 = degreeTwelveModelBFlatFrontierState021 := by
  unfold degreeTwelveModelBFrontierState021 degreeTwelveModelBFlatFrontierState021
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState022 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState022_eq_flat :
    degreeTwelveModelBFrontierState022 = degreeTwelveModelBFlatFrontierState022 := by
  unfold degreeTwelveModelBFrontierState022 degreeTwelveModelBFlatFrontierState022
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState023 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState023_eq_flat :
    degreeTwelveModelBFrontierState023 = degreeTwelveModelBFlatFrontierState023 := by
  unfold degreeTwelveModelBFrontierState023 degreeTwelveModelBFlatFrontierState023
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState024 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState024_eq_flat :
    degreeTwelveModelBFrontierState024 = degreeTwelveModelBFlatFrontierState024 := by
  unfold degreeTwelveModelBFrontierState024 degreeTwelveModelBFlatFrontierState024
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState025 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState025_eq_flat :
    degreeTwelveModelBFrontierState025 = degreeTwelveModelBFlatFrontierState025 := by
  unfold degreeTwelveModelBFrontierState025 degreeTwelveModelBFlatFrontierState025
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState026 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState026_eq_flat :
    degreeTwelveModelBFrontierState026 = degreeTwelveModelBFlatFrontierState026 := by
  unfold degreeTwelveModelBFrontierState026 degreeTwelveModelBFlatFrontierState026
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState027 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState027_eq_flat :
    degreeTwelveModelBFrontierState027 = degreeTwelveModelBFlatFrontierState027 := by
  unfold degreeTwelveModelBFrontierState027 degreeTwelveModelBFlatFrontierState027
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState028 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState028_eq_flat :
    degreeTwelveModelBFrontierState028 = degreeTwelveModelBFlatFrontierState028 := by
  unfold degreeTwelveModelBFrontierState028 degreeTwelveModelBFlatFrontierState028
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState029 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (7, 9), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState029_eq_flat :
    degreeTwelveModelBFrontierState029 = degreeTwelveModelBFlatFrontierState029 := by
  unfold degreeTwelveModelBFrontierState029 degreeTwelveModelBFlatFrontierState029
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState030 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (7, 10), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState030_eq_flat :
    degreeTwelveModelBFrontierState030 = degreeTwelveModelBFlatFrontierState030 := by
  unfold degreeTwelveModelBFrontierState030 degreeTwelveModelBFlatFrontierState030
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState031 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (7, 11), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState031_eq_flat :
    degreeTwelveModelBFrontierState031 = degreeTwelveModelBFlatFrontierState031 := by
  unfold degreeTwelveModelBFrontierState031 degreeTwelveModelBFlatFrontierState031
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState032 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 9), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState032_eq_flat :
    degreeTwelveModelBFrontierState032 = degreeTwelveModelBFlatFrontierState032 := by
  unfold degreeTwelveModelBFrontierState032 degreeTwelveModelBFlatFrontierState032
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState033 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 9), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState033_eq_flat :
    degreeTwelveModelBFrontierState033 = degreeTwelveModelBFlatFrontierState033 := by
  unfold degreeTwelveModelBFrontierState033 degreeTwelveModelBFlatFrontierState033
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState034 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 10), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState034_eq_flat :
    degreeTwelveModelBFrontierState034 = degreeTwelveModelBFlatFrontierState034 := by
  unfold degreeTwelveModelBFrontierState034 degreeTwelveModelBFlatFrontierState034
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState035 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 10), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState035_eq_flat :
    degreeTwelveModelBFrontierState035 = degreeTwelveModelBFlatFrontierState035 := by
  unfold degreeTwelveModelBFrontierState035 degreeTwelveModelBFlatFrontierState035
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState036 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 11), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState036_eq_flat :
    degreeTwelveModelBFrontierState036 = degreeTwelveModelBFlatFrontierState036 := by
  unfold degreeTwelveModelBFrontierState036 degreeTwelveModelBFlatFrontierState036
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState037 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 11), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState037_eq_flat :
    degreeTwelveModelBFrontierState037 = degreeTwelveModelBFlatFrontierState037 := by
  unfold degreeTwelveModelBFrontierState037 degreeTwelveModelBFlatFrontierState037
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState038 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState038_eq_flat :
    degreeTwelveModelBFrontierState038 = degreeTwelveModelBFlatFrontierState038 := by
  unfold degreeTwelveModelBFrontierState038 degreeTwelveModelBFlatFrontierState038
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState039 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (7, 9), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState039_eq_flat :
    degreeTwelveModelBFrontierState039 = degreeTwelveModelBFlatFrontierState039 := by
  unfold degreeTwelveModelBFrontierState039 degreeTwelveModelBFlatFrontierState039
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState040 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (7, 10), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState040_eq_flat :
    degreeTwelveModelBFrontierState040 = degreeTwelveModelBFlatFrontierState040 := by
  unfold degreeTwelveModelBFrontierState040 degreeTwelveModelBFlatFrontierState040
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState041 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (7, 11), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState041_eq_flat :
    degreeTwelveModelBFrontierState041 = degreeTwelveModelBFlatFrontierState041 := by
  unfold degreeTwelveModelBFrontierState041 degreeTwelveModelBFlatFrontierState041
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState042 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 9), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState042_eq_flat :
    degreeTwelveModelBFrontierState042 = degreeTwelveModelBFlatFrontierState042 := by
  unfold degreeTwelveModelBFrontierState042 degreeTwelveModelBFlatFrontierState042
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState043 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 9), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState043_eq_flat :
    degreeTwelveModelBFrontierState043 = degreeTwelveModelBFlatFrontierState043 := by
  unfold degreeTwelveModelBFrontierState043 degreeTwelveModelBFlatFrontierState043
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState044 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 10), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState044_eq_flat :
    degreeTwelveModelBFrontierState044 = degreeTwelveModelBFlatFrontierState044 := by
  unfold degreeTwelveModelBFrontierState044 degreeTwelveModelBFlatFrontierState044
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState045 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 10), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState045_eq_flat :
    degreeTwelveModelBFrontierState045 = degreeTwelveModelBFlatFrontierState045 := by
  unfold degreeTwelveModelBFrontierState045 degreeTwelveModelBFlatFrontierState045
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState046 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 11), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState046_eq_flat :
    degreeTwelveModelBFrontierState046 = degreeTwelveModelBFlatFrontierState046 := by
  unfold degreeTwelveModelBFrontierState046 degreeTwelveModelBFlatFrontierState046
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState047 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 11), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState047_eq_flat :
    degreeTwelveModelBFrontierState047 = degreeTwelveModelBFlatFrontierState047 := by
  unfold degreeTwelveModelBFrontierState047 degreeTwelveModelBFlatFrontierState047
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState048 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState048_eq_flat :
    degreeTwelveModelBFrontierState048 = degreeTwelveModelBFlatFrontierState048 := by
  unfold degreeTwelveModelBFrontierState048 degreeTwelveModelBFlatFrontierState048
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState049 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (7, 9), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState049_eq_flat :
    degreeTwelveModelBFrontierState049 = degreeTwelveModelBFlatFrontierState049 := by
  unfold degreeTwelveModelBFrontierState049 degreeTwelveModelBFlatFrontierState049
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState050 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (7, 10), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState050_eq_flat :
    degreeTwelveModelBFrontierState050 = degreeTwelveModelBFlatFrontierState050 := by
  unfold degreeTwelveModelBFrontierState050 degreeTwelveModelBFlatFrontierState050
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState051 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (7, 11), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState051_eq_flat :
    degreeTwelveModelBFrontierState051 = degreeTwelveModelBFlatFrontierState051 := by
  unfold degreeTwelveModelBFrontierState051 degreeTwelveModelBFlatFrontierState051
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState052 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 9), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState052_eq_flat :
    degreeTwelveModelBFrontierState052 = degreeTwelveModelBFlatFrontierState052 := by
  unfold degreeTwelveModelBFrontierState052 degreeTwelveModelBFlatFrontierState052
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState053 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 9), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState053_eq_flat :
    degreeTwelveModelBFrontierState053 = degreeTwelveModelBFlatFrontierState053 := by
  unfold degreeTwelveModelBFrontierState053 degreeTwelveModelBFlatFrontierState053
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState054 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 10), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState054_eq_flat :
    degreeTwelveModelBFrontierState054 = degreeTwelveModelBFlatFrontierState054 := by
  unfold degreeTwelveModelBFrontierState054 degreeTwelveModelBFlatFrontierState054
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState055 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 10), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState055_eq_flat :
    degreeTwelveModelBFrontierState055 = degreeTwelveModelBFlatFrontierState055 := by
  unfold degreeTwelveModelBFrontierState055 degreeTwelveModelBFlatFrontierState055
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState056 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 11), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState056_eq_flat :
    degreeTwelveModelBFrontierState056 = degreeTwelveModelBFlatFrontierState056 := by
  unfold degreeTwelveModelBFrontierState056 degreeTwelveModelBFlatFrontierState056
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState057 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 11), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState057_eq_flat :
    degreeTwelveModelBFrontierState057 = degreeTwelveModelBFlatFrontierState057 := by
  unfold degreeTwelveModelBFrontierState057 degreeTwelveModelBFlatFrontierState057
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState058 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState058_eq_flat :
    degreeTwelveModelBFrontierState058 = degreeTwelveModelBFlatFrontierState058 := by
  unfold degreeTwelveModelBFrontierState058 degreeTwelveModelBFlatFrontierState058
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState059 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (4, 9), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState059_eq_flat :
    degreeTwelveModelBFrontierState059 = degreeTwelveModelBFlatFrontierState059 := by
  unfold degreeTwelveModelBFrontierState059 degreeTwelveModelBFlatFrontierState059
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState060 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (4, 10), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState060_eq_flat :
    degreeTwelveModelBFrontierState060 = degreeTwelveModelBFlatFrontierState060 := by
  unfold degreeTwelveModelBFrontierState060 degreeTwelveModelBFlatFrontierState060
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState061 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (4, 11), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState061_eq_flat :
    degreeTwelveModelBFrontierState061 = degreeTwelveModelBFlatFrontierState061 := by
  unfold degreeTwelveModelBFrontierState061 degreeTwelveModelBFlatFrontierState061
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState062 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 9), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState062_eq_flat :
    degreeTwelveModelBFrontierState062 = degreeTwelveModelBFlatFrontierState062 := by
  unfold degreeTwelveModelBFrontierState062 degreeTwelveModelBFlatFrontierState062
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState063 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 9), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState063_eq_flat :
    degreeTwelveModelBFrontierState063 = degreeTwelveModelBFlatFrontierState063 := by
  unfold degreeTwelveModelBFrontierState063 degreeTwelveModelBFlatFrontierState063
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
