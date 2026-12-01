module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates00

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelAFlatFrontierState000 : InvolutionFrontierState 12 :=
  ⟨1, [], degreeTwelveFirstMatchEquiv [] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState000_eq_flat :
    degreeTwelveModelAFrontierState000 = degreeTwelveModelAFlatFrontierState000 := by
  unfold degreeTwelveModelAFrontierState000 degreeTwelveModelAFlatFrontierState000
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState001 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState001_eq_flat :
    degreeTwelveModelAFrontierState001 = degreeTwelveModelAFlatFrontierState001 := by
  unfold degreeTwelveModelAFrontierState001 degreeTwelveModelAFlatFrontierState001
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState002 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState002_eq_flat :
    degreeTwelveModelAFrontierState002 = degreeTwelveModelAFlatFrontierState002 := by
  unfold degreeTwelveModelAFrontierState002 degreeTwelveModelAFlatFrontierState002
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState003 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState003_eq_flat :
    degreeTwelveModelAFrontierState003 = degreeTwelveModelAFlatFrontierState003 := by
  unfold degreeTwelveModelAFrontierState003 degreeTwelveModelAFlatFrontierState003
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState004 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState004_eq_flat :
    degreeTwelveModelAFrontierState004 = degreeTwelveModelAFlatFrontierState004 := by
  unfold degreeTwelveModelAFrontierState004 degreeTwelveModelAFlatFrontierState004
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState005 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState005_eq_flat :
    degreeTwelveModelAFrontierState005 = degreeTwelveModelAFlatFrontierState005 := by
  unfold degreeTwelveModelAFrontierState005 degreeTwelveModelAFlatFrontierState005
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState006 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState006_eq_flat :
    degreeTwelveModelAFrontierState006 = degreeTwelveModelAFlatFrontierState006 := by
  unfold degreeTwelveModelAFrontierState006 degreeTwelveModelAFlatFrontierState006
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState007 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState007_eq_flat :
    degreeTwelveModelAFrontierState007 = degreeTwelveModelAFlatFrontierState007 := by
  unfold degreeTwelveModelAFrontierState007 degreeTwelveModelAFlatFrontierState007
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState008 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState008_eq_flat :
    degreeTwelveModelAFrontierState008 = degreeTwelveModelAFlatFrontierState008 := by
  unfold degreeTwelveModelAFrontierState008 degreeTwelveModelAFlatFrontierState008
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState009 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState009_eq_flat :
    degreeTwelveModelAFrontierState009 = degreeTwelveModelAFlatFrontierState009 := by
  unfold degreeTwelveModelAFrontierState009 degreeTwelveModelAFlatFrontierState009
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState010 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState010_eq_flat :
    degreeTwelveModelAFrontierState010 = degreeTwelveModelAFlatFrontierState010 := by
  unfold degreeTwelveModelAFrontierState010 degreeTwelveModelAFlatFrontierState010
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState011 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState011_eq_flat :
    degreeTwelveModelAFrontierState011 = degreeTwelveModelAFlatFrontierState011 := by
  unfold degreeTwelveModelAFrontierState011 degreeTwelveModelAFlatFrontierState011
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState012 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState012_eq_flat :
    degreeTwelveModelAFrontierState012 = degreeTwelveModelAFlatFrontierState012 := by
  unfold degreeTwelveModelAFrontierState012 degreeTwelveModelAFlatFrontierState012
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState013 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState013_eq_flat :
    degreeTwelveModelAFrontierState013 = degreeTwelveModelAFlatFrontierState013 := by
  unfold degreeTwelveModelAFrontierState013 degreeTwelveModelAFlatFrontierState013
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState014 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (5, 9), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState014_eq_flat :
    degreeTwelveModelAFrontierState014 = degreeTwelveModelAFlatFrontierState014 := by
  unfold degreeTwelveModelAFrontierState014 degreeTwelveModelAFlatFrontierState014
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState015 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (5, 9), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState015_eq_flat :
    degreeTwelveModelAFrontierState015 = degreeTwelveModelAFlatFrontierState015 := by
  unfold degreeTwelveModelAFrontierState015 degreeTwelveModelAFlatFrontierState015
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState016 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (5, 9), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState016_eq_flat :
    degreeTwelveModelAFrontierState016 = degreeTwelveModelAFlatFrontierState016 := by
  unfold degreeTwelveModelAFrontierState016 degreeTwelveModelAFlatFrontierState016
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState017 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (5, 9), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState017_eq_flat :
    degreeTwelveModelAFrontierState017 = degreeTwelveModelAFlatFrontierState017 := by
  unfold degreeTwelveModelAFrontierState017 degreeTwelveModelAFlatFrontierState017
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState018 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (5, 9), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState018_eq_flat :
    degreeTwelveModelAFrontierState018 = degreeTwelveModelAFlatFrontierState018 := by
  unfold degreeTwelveModelAFrontierState018 degreeTwelveModelAFlatFrontierState018
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState019 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (5, 9), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState019_eq_flat :
    degreeTwelveModelAFrontierState019 = degreeTwelveModelAFlatFrontierState019 := by
  unfold degreeTwelveModelAFrontierState019 degreeTwelveModelAFlatFrontierState019
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState020 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState020_eq_flat :
    degreeTwelveModelAFrontierState020 = degreeTwelveModelAFlatFrontierState020 := by
  unfold degreeTwelveModelAFrontierState020 degreeTwelveModelAFlatFrontierState020
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState021 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (5, 10), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState021_eq_flat :
    degreeTwelveModelAFrontierState021 = degreeTwelveModelAFlatFrontierState021 := by
  unfold degreeTwelveModelAFrontierState021 degreeTwelveModelAFlatFrontierState021
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState022 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (5, 10), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState022_eq_flat :
    degreeTwelveModelAFrontierState022 = degreeTwelveModelAFlatFrontierState022 := by
  unfold degreeTwelveModelAFrontierState022 degreeTwelveModelAFlatFrontierState022
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState023 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (5, 10), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState023_eq_flat :
    degreeTwelveModelAFrontierState023 = degreeTwelveModelAFlatFrontierState023 := by
  unfold degreeTwelveModelAFrontierState023 degreeTwelveModelAFlatFrontierState023
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState024 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (5, 10), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState024_eq_flat :
    degreeTwelveModelAFrontierState024 = degreeTwelveModelAFlatFrontierState024 := by
  unfold degreeTwelveModelAFrontierState024 degreeTwelveModelAFlatFrontierState024
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState025 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (5, 10), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState025_eq_flat :
    degreeTwelveModelAFrontierState025 = degreeTwelveModelAFlatFrontierState025 := by
  unfold degreeTwelveModelAFrontierState025 degreeTwelveModelAFlatFrontierState025
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState026 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (5, 10), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState026_eq_flat :
    degreeTwelveModelAFrontierState026 = degreeTwelveModelAFlatFrontierState026 := by
  unfold degreeTwelveModelAFrontierState026 degreeTwelveModelAFlatFrontierState026
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState027 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState027_eq_flat :
    degreeTwelveModelAFrontierState027 = degreeTwelveModelAFlatFrontierState027 := by
  unfold degreeTwelveModelAFrontierState027 degreeTwelveModelAFlatFrontierState027
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState028 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (5, 11), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState028_eq_flat :
    degreeTwelveModelAFrontierState028 = degreeTwelveModelAFlatFrontierState028 := by
  unfold degreeTwelveModelAFrontierState028 degreeTwelveModelAFlatFrontierState028
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState029 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (5, 11), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState029_eq_flat :
    degreeTwelveModelAFrontierState029 = degreeTwelveModelAFlatFrontierState029 := by
  unfold degreeTwelveModelAFrontierState029 degreeTwelveModelAFlatFrontierState029
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState030 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (5, 11), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState030_eq_flat :
    degreeTwelveModelAFrontierState030 = degreeTwelveModelAFlatFrontierState030 := by
  unfold degreeTwelveModelAFrontierState030 degreeTwelveModelAFlatFrontierState030
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState031 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (5, 11), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState031_eq_flat :
    degreeTwelveModelAFrontierState031 = degreeTwelveModelAFlatFrontierState031 := by
  unfold degreeTwelveModelAFrontierState031 degreeTwelveModelAFlatFrontierState031
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState032 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (5, 11), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState032_eq_flat :
    degreeTwelveModelAFrontierState032 = degreeTwelveModelAFlatFrontierState032 := by
  unfold degreeTwelveModelAFrontierState032 degreeTwelveModelAFlatFrontierState032
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState033 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (5, 11), (3, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState033_eq_flat :
    degreeTwelveModelAFrontierState033 = degreeTwelveModelAFlatFrontierState033 := by
  unfold degreeTwelveModelAFrontierState033 degreeTwelveModelAFlatFrontierState033
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState034 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState034_eq_flat :
    degreeTwelveModelAFrontierState034 = degreeTwelveModelAFlatFrontierState034 := by
  unfold degreeTwelveModelAFrontierState034 degreeTwelveModelAFlatFrontierState034
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState035 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (4, 9), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState035_eq_flat :
    degreeTwelveModelAFrontierState035 = degreeTwelveModelAFlatFrontierState035 := by
  unfold degreeTwelveModelAFrontierState035 degreeTwelveModelAFlatFrontierState035
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState036 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (4, 9), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState036_eq_flat :
    degreeTwelveModelAFrontierState036 = degreeTwelveModelAFlatFrontierState036 := by
  unfold degreeTwelveModelAFrontierState036 degreeTwelveModelAFlatFrontierState036
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState037 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (4, 9), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState037_eq_flat :
    degreeTwelveModelAFrontierState037 = degreeTwelveModelAFlatFrontierState037 := by
  unfold degreeTwelveModelAFrontierState037 degreeTwelveModelAFlatFrontierState037
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState038 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (4, 9), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState038_eq_flat :
    degreeTwelveModelAFrontierState038 = degreeTwelveModelAFlatFrontierState038 := by
  unfold degreeTwelveModelAFrontierState038 degreeTwelveModelAFlatFrontierState038
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState039 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (4, 9), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState039_eq_flat :
    degreeTwelveModelAFrontierState039 = degreeTwelveModelAFlatFrontierState039 := by
  unfold degreeTwelveModelAFrontierState039 degreeTwelveModelAFlatFrontierState039
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState040 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (4, 9), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState040_eq_flat :
    degreeTwelveModelAFrontierState040 = degreeTwelveModelAFlatFrontierState040 := by
  unfold degreeTwelveModelAFrontierState040 degreeTwelveModelAFlatFrontierState040
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState041 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState041_eq_flat :
    degreeTwelveModelAFrontierState041 = degreeTwelveModelAFlatFrontierState041 := by
  unfold degreeTwelveModelAFrontierState041 degreeTwelveModelAFlatFrontierState041
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState042 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (4, 10), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState042_eq_flat :
    degreeTwelveModelAFrontierState042 = degreeTwelveModelAFlatFrontierState042 := by
  unfold degreeTwelveModelAFrontierState042 degreeTwelveModelAFlatFrontierState042
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState043 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (4, 10), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState043_eq_flat :
    degreeTwelveModelAFrontierState043 = degreeTwelveModelAFlatFrontierState043 := by
  unfold degreeTwelveModelAFrontierState043 degreeTwelveModelAFlatFrontierState043
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState044 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (4, 10), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState044_eq_flat :
    degreeTwelveModelAFrontierState044 = degreeTwelveModelAFlatFrontierState044 := by
  unfold degreeTwelveModelAFrontierState044 degreeTwelveModelAFlatFrontierState044
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState045 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (4, 10), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState045_eq_flat :
    degreeTwelveModelAFrontierState045 = degreeTwelveModelAFlatFrontierState045 := by
  unfold degreeTwelveModelAFrontierState045 degreeTwelveModelAFlatFrontierState045
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState046 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (4, 10), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState046_eq_flat :
    degreeTwelveModelAFrontierState046 = degreeTwelveModelAFlatFrontierState046 := by
  unfold degreeTwelveModelAFrontierState046 degreeTwelveModelAFlatFrontierState046
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState047 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (4, 10), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState047_eq_flat :
    degreeTwelveModelAFrontierState047 = degreeTwelveModelAFlatFrontierState047 := by
  unfold degreeTwelveModelAFrontierState047 degreeTwelveModelAFlatFrontierState047
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState048 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState048_eq_flat :
    degreeTwelveModelAFrontierState048 = degreeTwelveModelAFlatFrontierState048 := by
  unfold degreeTwelveModelAFrontierState048 degreeTwelveModelAFlatFrontierState048
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState049 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (4, 11), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState049_eq_flat :
    degreeTwelveModelAFrontierState049 = degreeTwelveModelAFlatFrontierState049 := by
  unfold degreeTwelveModelAFrontierState049 degreeTwelveModelAFlatFrontierState049
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState050 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (4, 11), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState050_eq_flat :
    degreeTwelveModelAFrontierState050 = degreeTwelveModelAFlatFrontierState050 := by
  unfold degreeTwelveModelAFrontierState050 degreeTwelveModelAFlatFrontierState050
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState051 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (4, 11), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState051_eq_flat :
    degreeTwelveModelAFrontierState051 = degreeTwelveModelAFlatFrontierState051 := by
  unfold degreeTwelveModelAFrontierState051 degreeTwelveModelAFlatFrontierState051
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState052 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (4, 11), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState052_eq_flat :
    degreeTwelveModelAFrontierState052 = degreeTwelveModelAFlatFrontierState052 := by
  unfold degreeTwelveModelAFrontierState052 degreeTwelveModelAFlatFrontierState052
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState053 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (4, 11), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState053_eq_flat :
    degreeTwelveModelAFrontierState053 = degreeTwelveModelAFlatFrontierState053 := by
  unfold degreeTwelveModelAFrontierState053 degreeTwelveModelAFlatFrontierState053
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState054 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (4, 11), (3, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState054_eq_flat :
    degreeTwelveModelAFrontierState054 = degreeTwelveModelAFlatFrontierState054 := by
  unfold degreeTwelveModelAFrontierState054 degreeTwelveModelAFlatFrontierState054
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState055 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState055_eq_flat :
    degreeTwelveModelAFrontierState055 = degreeTwelveModelAFlatFrontierState055 := by
  unfold degreeTwelveModelAFrontierState055 degreeTwelveModelAFlatFrontierState055
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState056 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState056_eq_flat :
    degreeTwelveModelAFrontierState056 = degreeTwelveModelAFlatFrontierState056 := by
  unfold degreeTwelveModelAFrontierState056 degreeTwelveModelAFlatFrontierState056
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState057 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState057_eq_flat :
    degreeTwelveModelAFrontierState057 = degreeTwelveModelAFlatFrontierState057 := by
  unfold degreeTwelveModelAFrontierState057 degreeTwelveModelAFlatFrontierState057
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState058 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState058_eq_flat :
    degreeTwelveModelAFrontierState058 = degreeTwelveModelAFlatFrontierState058 := by
  unfold degreeTwelveModelAFrontierState058 degreeTwelveModelAFlatFrontierState058
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState059 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState059_eq_flat :
    degreeTwelveModelAFrontierState059 = degreeTwelveModelAFlatFrontierState059 := by
  unfold degreeTwelveModelAFrontierState059 degreeTwelveModelAFlatFrontierState059
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState060 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState060_eq_flat :
    degreeTwelveModelAFrontierState060 = degreeTwelveModelAFlatFrontierState060 := by
  unfold degreeTwelveModelAFrontierState060 degreeTwelveModelAFlatFrontierState060
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState061 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState061_eq_flat :
    degreeTwelveModelAFrontierState061 = degreeTwelveModelAFlatFrontierState061 := by
  unfold degreeTwelveModelAFrontierState061 degreeTwelveModelAFlatFrontierState061
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState062 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (4, 5), (3, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState062_eq_flat :
    degreeTwelveModelAFrontierState062 = degreeTwelveModelAFlatFrontierState062 := by
  unfold degreeTwelveModelAFrontierState062 degreeTwelveModelAFlatFrontierState062
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState063 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (4, 5), (3, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState063_eq_flat :
    degreeTwelveModelAFrontierState063 = degreeTwelveModelAFlatFrontierState063 := by
  unfold degreeTwelveModelAFrontierState063 degreeTwelveModelAFlatFrontierState063
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
