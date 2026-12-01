module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates02

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelAFlatFrontierState128 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 5), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState128_eq_flat :
    degreeTwelveModelAFrontierState128 = degreeTwelveModelAFlatFrontierState128 := by
  unfold degreeTwelveModelAFrontierState128 degreeTwelveModelAFlatFrontierState128
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState129 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 9), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState129_eq_flat :
    degreeTwelveModelAFrontierState129 = degreeTwelveModelAFlatFrontierState129 := by
  unfold degreeTwelveModelAFrontierState129 degreeTwelveModelAFlatFrontierState129
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState130 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 10), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState130_eq_flat :
    degreeTwelveModelAFrontierState130 = degreeTwelveModelAFlatFrontierState130 := by
  unfold degreeTwelveModelAFrontierState130 degreeTwelveModelAFlatFrontierState130
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState131 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 11), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState131_eq_flat :
    degreeTwelveModelAFrontierState131 = degreeTwelveModelAFlatFrontierState131 := by
  unfold degreeTwelveModelAFrontierState131 degreeTwelveModelAFlatFrontierState131
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState132 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState132_eq_flat :
    degreeTwelveModelAFrontierState132 = degreeTwelveModelAFlatFrontierState132 := by
  unfold degreeTwelveModelAFrontierState132 degreeTwelveModelAFlatFrontierState132
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState133 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 4), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState133_eq_flat :
    degreeTwelveModelAFrontierState133 = degreeTwelveModelAFlatFrontierState133 := by
  unfold degreeTwelveModelAFrontierState133 degreeTwelveModelAFlatFrontierState133
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState134 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 4), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState134_eq_flat :
    degreeTwelveModelAFrontierState134 = degreeTwelveModelAFlatFrontierState134 := by
  unfold degreeTwelveModelAFrontierState134 degreeTwelveModelAFlatFrontierState134
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState135 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 4), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState135_eq_flat :
    degreeTwelveModelAFrontierState135 = degreeTwelveModelAFlatFrontierState135 := by
  unfold degreeTwelveModelAFrontierState135 degreeTwelveModelAFlatFrontierState135
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState136 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 5), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState136_eq_flat :
    degreeTwelveModelAFrontierState136 = degreeTwelveModelAFlatFrontierState136 := by
  unfold degreeTwelveModelAFrontierState136 degreeTwelveModelAFlatFrontierState136
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState137 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 5), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState137_eq_flat :
    degreeTwelveModelAFrontierState137 = degreeTwelveModelAFlatFrontierState137 := by
  unfold degreeTwelveModelAFrontierState137 degreeTwelveModelAFlatFrontierState137
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState138 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 5), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState138_eq_flat :
    degreeTwelveModelAFrontierState138 = degreeTwelveModelAFlatFrontierState138 := by
  unfold degreeTwelveModelAFrontierState138 degreeTwelveModelAFlatFrontierState138
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState139 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 9), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState139_eq_flat :
    degreeTwelveModelAFrontierState139 = degreeTwelveModelAFlatFrontierState139 := by
  unfold degreeTwelveModelAFrontierState139 degreeTwelveModelAFlatFrontierState139
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState140 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 10), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState140_eq_flat :
    degreeTwelveModelAFrontierState140 = degreeTwelveModelAFlatFrontierState140 := by
  unfold degreeTwelveModelAFrontierState140 degreeTwelveModelAFlatFrontierState140
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState141 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 11), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState141_eq_flat :
    degreeTwelveModelAFrontierState141 = degreeTwelveModelAFlatFrontierState141 := by
  unfold degreeTwelveModelAFrontierState141 degreeTwelveModelAFlatFrontierState141
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState142 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState142_eq_flat :
    degreeTwelveModelAFrontierState142 = degreeTwelveModelAFlatFrontierState142 := by
  unfold degreeTwelveModelAFrontierState142 degreeTwelveModelAFlatFrontierState142
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState143 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState143_eq_flat :
    degreeTwelveModelAFrontierState143 = degreeTwelveModelAFlatFrontierState143 := by
  unfold degreeTwelveModelAFrontierState143 degreeTwelveModelAFlatFrontierState143
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState144 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState144_eq_flat :
    degreeTwelveModelAFrontierState144 = degreeTwelveModelAFlatFrontierState144 := by
  unfold degreeTwelveModelAFrontierState144 degreeTwelveModelAFlatFrontierState144
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState145 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState145_eq_flat :
    degreeTwelveModelAFrontierState145 = degreeTwelveModelAFlatFrontierState145 := by
  unfold degreeTwelveModelAFrontierState145 degreeTwelveModelAFlatFrontierState145
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState146 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState146_eq_flat :
    degreeTwelveModelAFrontierState146 = degreeTwelveModelAFlatFrontierState146 := by
  unfold degreeTwelveModelAFrontierState146 degreeTwelveModelAFlatFrontierState146
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState147 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState147_eq_flat :
    degreeTwelveModelAFrontierState147 = degreeTwelveModelAFlatFrontierState147 := by
  unfold degreeTwelveModelAFrontierState147 degreeTwelveModelAFlatFrontierState147
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState148 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState148_eq_flat :
    degreeTwelveModelAFrontierState148 = degreeTwelveModelAFlatFrontierState148 := by
  unfold degreeTwelveModelAFrontierState148 degreeTwelveModelAFlatFrontierState148
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState149 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState149_eq_flat :
    degreeTwelveModelAFrontierState149 = degreeTwelveModelAFlatFrontierState149 := by
  unfold degreeTwelveModelAFrontierState149 degreeTwelveModelAFlatFrontierState149
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState150 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState150_eq_flat :
    degreeTwelveModelAFrontierState150 = degreeTwelveModelAFlatFrontierState150 := by
  unfold degreeTwelveModelAFrontierState150 degreeTwelveModelAFlatFrontierState150
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState151 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState151_eq_flat :
    degreeTwelveModelAFrontierState151 = degreeTwelveModelAFlatFrontierState151 := by
  unfold degreeTwelveModelAFrontierState151 degreeTwelveModelAFlatFrontierState151
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState152 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 4), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState152_eq_flat :
    degreeTwelveModelAFrontierState152 = degreeTwelveModelAFlatFrontierState152 := by
  unfold degreeTwelveModelAFrontierState152 degreeTwelveModelAFlatFrontierState152
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState153 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (5, 10), (3, 4), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState153_eq_flat :
    degreeTwelveModelAFrontierState153 = degreeTwelveModelAFlatFrontierState153 := by
  unfold degreeTwelveModelAFrontierState153 degreeTwelveModelAFlatFrontierState153
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState154 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (5, 10), (3, 4), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState154_eq_flat :
    degreeTwelveModelAFrontierState154 = degreeTwelveModelAFlatFrontierState154 := by
  unfold degreeTwelveModelAFrontierState154 degreeTwelveModelAFlatFrontierState154
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState155 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (5, 10), (3, 4), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState155_eq_flat :
    degreeTwelveModelAFrontierState155 = degreeTwelveModelAFlatFrontierState155 := by
  unfold degreeTwelveModelAFrontierState155 degreeTwelveModelAFlatFrontierState155
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState156 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 4), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState156_eq_flat :
    degreeTwelveModelAFrontierState156 = degreeTwelveModelAFlatFrontierState156 := by
  unfold degreeTwelveModelAFrontierState156 degreeTwelveModelAFlatFrontierState156
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState157 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (5, 11), (3, 4), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState157_eq_flat :
    degreeTwelveModelAFrontierState157 = degreeTwelveModelAFlatFrontierState157 := by
  unfold degreeTwelveModelAFrontierState157 degreeTwelveModelAFlatFrontierState157
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState158 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (5, 11), (3, 4), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState158_eq_flat :
    degreeTwelveModelAFrontierState158 = degreeTwelveModelAFlatFrontierState158 := by
  unfold degreeTwelveModelAFrontierState158 degreeTwelveModelAFlatFrontierState158
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState159 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (5, 11), (3, 4), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState159_eq_flat :
    degreeTwelveModelAFrontierState159 = degreeTwelveModelAFlatFrontierState159 := by
  unfold degreeTwelveModelAFrontierState159 degreeTwelveModelAFlatFrontierState159
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState160 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 5), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState160_eq_flat :
    degreeTwelveModelAFrontierState160 = degreeTwelveModelAFlatFrontierState160 := by
  unfold degreeTwelveModelAFrontierState160 degreeTwelveModelAFlatFrontierState160
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState161 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (4, 10), (3, 5), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState161_eq_flat :
    degreeTwelveModelAFrontierState161 = degreeTwelveModelAFlatFrontierState161 := by
  unfold degreeTwelveModelAFrontierState161 degreeTwelveModelAFlatFrontierState161
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState162 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (4, 10), (3, 5), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState162_eq_flat :
    degreeTwelveModelAFrontierState162 = degreeTwelveModelAFlatFrontierState162 := by
  unfold degreeTwelveModelAFrontierState162 degreeTwelveModelAFlatFrontierState162
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState163 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (4, 10), (3, 5), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState163_eq_flat :
    degreeTwelveModelAFrontierState163 = degreeTwelveModelAFlatFrontierState163 := by
  unfold degreeTwelveModelAFrontierState163 degreeTwelveModelAFlatFrontierState163
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState164 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 5), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState164_eq_flat :
    degreeTwelveModelAFrontierState164 = degreeTwelveModelAFlatFrontierState164 := by
  unfold degreeTwelveModelAFrontierState164 degreeTwelveModelAFlatFrontierState164
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState165 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (4, 11), (3, 5), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState165_eq_flat :
    degreeTwelveModelAFrontierState165 = degreeTwelveModelAFlatFrontierState165 := by
  unfold degreeTwelveModelAFrontierState165 degreeTwelveModelAFlatFrontierState165
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState166 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (4, 11), (3, 5), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState166_eq_flat :
    degreeTwelveModelAFrontierState166 = degreeTwelveModelAFlatFrontierState166 := by
  unfold degreeTwelveModelAFrontierState166 degreeTwelveModelAFlatFrontierState166
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState167 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (4, 11), (3, 5), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState167_eq_flat :
    degreeTwelveModelAFrontierState167 = degreeTwelveModelAFlatFrontierState167 := by
  unfold degreeTwelveModelAFrontierState167 degreeTwelveModelAFlatFrontierState167
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState168 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState168_eq_flat :
    degreeTwelveModelAFrontierState168 = degreeTwelveModelAFlatFrontierState168 := by
  unfold degreeTwelveModelAFrontierState168 degreeTwelveModelAFlatFrontierState168
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState169 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState169_eq_flat :
    degreeTwelveModelAFrontierState169 = degreeTwelveModelAFlatFrontierState169 := by
  unfold degreeTwelveModelAFrontierState169 degreeTwelveModelAFlatFrontierState169
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState170 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState170_eq_flat :
    degreeTwelveModelAFrontierState170 = degreeTwelveModelAFlatFrontierState170 := by
  unfold degreeTwelveModelAFrontierState170 degreeTwelveModelAFlatFrontierState170
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState171 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState171_eq_flat :
    degreeTwelveModelAFrontierState171 = degreeTwelveModelAFlatFrontierState171 := by
  unfold degreeTwelveModelAFrontierState171 degreeTwelveModelAFlatFrontierState171
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState172 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState172_eq_flat :
    degreeTwelveModelAFrontierState172 = degreeTwelveModelAFlatFrontierState172 := by
  unfold degreeTwelveModelAFrontierState172 degreeTwelveModelAFlatFrontierState172
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState173 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState173_eq_flat :
    degreeTwelveModelAFrontierState173 = degreeTwelveModelAFlatFrontierState173 := by
  unfold degreeTwelveModelAFrontierState173 degreeTwelveModelAFlatFrontierState173
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState174 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 10), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState174_eq_flat :
    degreeTwelveModelAFrontierState174 = degreeTwelveModelAFlatFrontierState174 := by
  unfold degreeTwelveModelAFrontierState174 degreeTwelveModelAFlatFrontierState174
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState175 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (4, 5), (3, 10), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState175_eq_flat :
    degreeTwelveModelAFrontierState175 = degreeTwelveModelAFlatFrontierState175 := by
  unfold degreeTwelveModelAFrontierState175 degreeTwelveModelAFlatFrontierState175
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState176 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (4, 5), (3, 10), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState176_eq_flat :
    degreeTwelveModelAFrontierState176 = degreeTwelveModelAFlatFrontierState176 := by
  unfold degreeTwelveModelAFrontierState176 degreeTwelveModelAFlatFrontierState176
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState177 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (4, 5), (3, 10), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState177_eq_flat :
    degreeTwelveModelAFrontierState177 = degreeTwelveModelAFlatFrontierState177 := by
  unfold degreeTwelveModelAFrontierState177 degreeTwelveModelAFlatFrontierState177
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState178 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 11), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState178_eq_flat :
    degreeTwelveModelAFrontierState178 = degreeTwelveModelAFlatFrontierState178 := by
  unfold degreeTwelveModelAFrontierState178 degreeTwelveModelAFlatFrontierState178
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState179 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (4, 5), (3, 11), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState179_eq_flat :
    degreeTwelveModelAFrontierState179 = degreeTwelveModelAFlatFrontierState179 := by
  unfold degreeTwelveModelAFrontierState179 degreeTwelveModelAFlatFrontierState179
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState180 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (4, 5), (3, 11), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState180_eq_flat :
    degreeTwelveModelAFrontierState180 = degreeTwelveModelAFlatFrontierState180 := by
  unfold degreeTwelveModelAFrontierState180 degreeTwelveModelAFlatFrontierState180
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState181 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (4, 5), (3, 11), (2, 9), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState181_eq_flat :
    degreeTwelveModelAFrontierState181 = degreeTwelveModelAFlatFrontierState181 := by
  unfold degreeTwelveModelAFrontierState181 degreeTwelveModelAFlatFrontierState181
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState182 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 10), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState182_eq_flat :
    degreeTwelveModelAFrontierState182 = degreeTwelveModelAFlatFrontierState182 := by
  unfold degreeTwelveModelAFrontierState182 degreeTwelveModelAFlatFrontierState182
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState183 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (2, 10), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState183_eq_flat :
    degreeTwelveModelAFrontierState183 = degreeTwelveModelAFlatFrontierState183 := by
  unfold degreeTwelveModelAFrontierState183 degreeTwelveModelAFlatFrontierState183
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState184 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (2, 10), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState184_eq_flat :
    degreeTwelveModelAFrontierState184 = degreeTwelveModelAFlatFrontierState184 := by
  unfold degreeTwelveModelAFrontierState184 degreeTwelveModelAFlatFrontierState184
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState185 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (2, 10), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState185_eq_flat :
    degreeTwelveModelAFrontierState185 = degreeTwelveModelAFlatFrontierState185 := by
  unfold degreeTwelveModelAFrontierState185 degreeTwelveModelAFlatFrontierState185
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState186 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (2, 10), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState186_eq_flat :
    degreeTwelveModelAFrontierState186 = degreeTwelveModelAFlatFrontierState186 := by
  unfold degreeTwelveModelAFrontierState186 degreeTwelveModelAFlatFrontierState186
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState187 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (2, 10), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState187_eq_flat :
    degreeTwelveModelAFrontierState187 = degreeTwelveModelAFlatFrontierState187 := by
  unfold degreeTwelveModelAFrontierState187 degreeTwelveModelAFlatFrontierState187
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState188 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (2, 10), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState188_eq_flat :
    degreeTwelveModelAFrontierState188 = degreeTwelveModelAFlatFrontierState188 := by
  unfold degreeTwelveModelAFrontierState188 degreeTwelveModelAFlatFrontierState188
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState189 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (2, 10), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState189_eq_flat :
    degreeTwelveModelAFrontierState189 = degreeTwelveModelAFlatFrontierState189 := by
  unfold degreeTwelveModelAFrontierState189 degreeTwelveModelAFlatFrontierState189
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState190 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (2, 10), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState190_eq_flat :
    degreeTwelveModelAFrontierState190 = degreeTwelveModelAFlatFrontierState190 := by
  unfold degreeTwelveModelAFrontierState190 degreeTwelveModelAFlatFrontierState190
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState191 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (2, 10), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState191_eq_flat :
    degreeTwelveModelAFrontierState191 = degreeTwelveModelAFlatFrontierState191 := by
  unfold degreeTwelveModelAFrontierState191 degreeTwelveModelAFlatFrontierState191
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
