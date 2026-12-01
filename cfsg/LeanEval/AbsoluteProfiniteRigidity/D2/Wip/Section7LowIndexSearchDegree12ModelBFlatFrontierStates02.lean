module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates02

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelBFlatFrontierState128 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState128_eq_flat :
    degreeTwelveModelBFrontierState128 = degreeTwelveModelBFlatFrontierState128 := by
  unfold degreeTwelveModelBFrontierState128 degreeTwelveModelBFlatFrontierState128
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState129 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (7, 9), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState129_eq_flat :
    degreeTwelveModelBFrontierState129 = degreeTwelveModelBFlatFrontierState129 := by
  unfold degreeTwelveModelBFrontierState129 degreeTwelveModelBFlatFrontierState129
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState130 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (7, 10), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState130_eq_flat :
    degreeTwelveModelBFrontierState130 = degreeTwelveModelBFlatFrontierState130 := by
  unfold degreeTwelveModelBFrontierState130 degreeTwelveModelBFlatFrontierState130
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState131 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (7, 11), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState131_eq_flat :
    degreeTwelveModelBFrontierState131 = degreeTwelveModelBFlatFrontierState131 := by
  unfold degreeTwelveModelBFrontierState131 degreeTwelveModelBFlatFrontierState131
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState132 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 9), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState132_eq_flat :
    degreeTwelveModelBFrontierState132 = degreeTwelveModelBFlatFrontierState132 := by
  unfold degreeTwelveModelBFrontierState132 degreeTwelveModelBFlatFrontierState132
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState133 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 9), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState133_eq_flat :
    degreeTwelveModelBFrontierState133 = degreeTwelveModelBFlatFrontierState133 := by
  unfold degreeTwelveModelBFrontierState133 degreeTwelveModelBFlatFrontierState133
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState134 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 10), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState134_eq_flat :
    degreeTwelveModelBFrontierState134 = degreeTwelveModelBFlatFrontierState134 := by
  unfold degreeTwelveModelBFrontierState134 degreeTwelveModelBFlatFrontierState134
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState135 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 10), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState135_eq_flat :
    degreeTwelveModelBFrontierState135 = degreeTwelveModelBFlatFrontierState135 := by
  unfold degreeTwelveModelBFrontierState135 degreeTwelveModelBFlatFrontierState135
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState136 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 11), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState136_eq_flat :
    degreeTwelveModelBFrontierState136 = degreeTwelveModelBFlatFrontierState136 := by
  unfold degreeTwelveModelBFrontierState136 degreeTwelveModelBFlatFrontierState136
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState137 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 11), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState137_eq_flat :
    degreeTwelveModelBFrontierState137 = degreeTwelveModelBFlatFrontierState137 := by
  unfold degreeTwelveModelBFrontierState137 degreeTwelveModelBFlatFrontierState137
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState138 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (5, 7), (4, 11), (2, 9), (1, 6), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState138_eq_flat :
    degreeTwelveModelBFrontierState138 = degreeTwelveModelBFlatFrontierState138 := by
  unfold degreeTwelveModelBFrontierState138 degreeTwelveModelBFlatFrontierState138
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState139 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (5, 7), (4, 9), (2, 10), (1, 6), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState139_eq_flat :
    degreeTwelveModelBFrontierState139 = degreeTwelveModelBFlatFrontierState139 := by
  unfold degreeTwelveModelBFrontierState139 degreeTwelveModelBFlatFrontierState139
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState140 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (5, 7), (4, 10), (2, 11), (1, 6), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState140_eq_flat :
    degreeTwelveModelBFrontierState140 = degreeTwelveModelBFlatFrontierState140 := by
  unfold degreeTwelveModelBFrontierState140 degreeTwelveModelBFlatFrontierState140
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState141 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (5, 8), (4, 11), (2, 9), (1, 7), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState141_eq_flat :
    degreeTwelveModelBFrontierState141 = degreeTwelveModelBFlatFrontierState141 := by
  unfold degreeTwelveModelBFrontierState141 degreeTwelveModelBFlatFrontierState141
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState142 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (5, 8), (4, 9), (2, 10), (1, 7), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState142_eq_flat :
    degreeTwelveModelBFrontierState142 = degreeTwelveModelBFlatFrontierState142 := by
  unfold degreeTwelveModelBFrontierState142 degreeTwelveModelBFlatFrontierState142
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState143 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (5, 8), (4, 10), (2, 11), (1, 7), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState143_eq_flat :
    degreeTwelveModelBFrontierState143 = degreeTwelveModelBFlatFrontierState143 := by
  unfold degreeTwelveModelBFrontierState143 degreeTwelveModelBFlatFrontierState143
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState144 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (5, 6), (4, 11), (2, 9), (1, 8), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState144_eq_flat :
    degreeTwelveModelBFrontierState144 = degreeTwelveModelBFlatFrontierState144 := by
  unfold degreeTwelveModelBFrontierState144 degreeTwelveModelBFlatFrontierState144
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState145 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (5, 6), (4, 9), (2, 10), (1, 8), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState145_eq_flat :
    degreeTwelveModelBFrontierState145 = degreeTwelveModelBFlatFrontierState145 := by
  unfold degreeTwelveModelBFrontierState145 degreeTwelveModelBFlatFrontierState145
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState146 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (5, 6), (4, 10), (2, 11), (1, 8), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState146_eq_flat :
    degreeTwelveModelBFrontierState146 = degreeTwelveModelBFlatFrontierState146 := by
  unfold degreeTwelveModelBFrontierState146 degreeTwelveModelBFlatFrontierState146
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState147 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (5, 10), (4, 8), (2, 6), (1, 9), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState147_eq_flat :
    degreeTwelveModelBFrontierState147 = degreeTwelveModelBFlatFrontierState147 := by
  unfold degreeTwelveModelBFrontierState147 degreeTwelveModelBFlatFrontierState147
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState148 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (5, 10), (4, 6), (2, 7), (1, 9), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState148_eq_flat :
    degreeTwelveModelBFrontierState148 = degreeTwelveModelBFlatFrontierState148 := by
  unfold degreeTwelveModelBFrontierState148 degreeTwelveModelBFlatFrontierState148
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState149 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (5, 10), (4, 7), (2, 8), (1, 9), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState149_eq_flat :
    degreeTwelveModelBFrontierState149 = degreeTwelveModelBFlatFrontierState149 := by
  unfold degreeTwelveModelBFrontierState149 degreeTwelveModelBFlatFrontierState149
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState150 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (5, 11), (4, 8), (2, 6), (1, 10), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState150_eq_flat :
    degreeTwelveModelBFrontierState150 = degreeTwelveModelBFlatFrontierState150 := by
  unfold degreeTwelveModelBFrontierState150 degreeTwelveModelBFlatFrontierState150
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState151 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (5, 11), (4, 6), (2, 7), (1, 10), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState151_eq_flat :
    degreeTwelveModelBFrontierState151 = degreeTwelveModelBFlatFrontierState151 := by
  unfold degreeTwelveModelBFrontierState151 degreeTwelveModelBFlatFrontierState151
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState152 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (5, 11), (4, 7), (2, 8), (1, 10), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState152_eq_flat :
    degreeTwelveModelBFrontierState152 = degreeTwelveModelBFlatFrontierState152 := by
  unfold degreeTwelveModelBFrontierState152 degreeTwelveModelBFlatFrontierState152
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState153 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (5, 9), (4, 8), (2, 6), (1, 11), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState153_eq_flat :
    degreeTwelveModelBFrontierState153 = degreeTwelveModelBFlatFrontierState153 := by
  unfold degreeTwelveModelBFrontierState153 degreeTwelveModelBFlatFrontierState153
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState154 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (5, 9), (4, 6), (2, 7), (1, 11), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState154_eq_flat :
    degreeTwelveModelBFrontierState154 = degreeTwelveModelBFlatFrontierState154 := by
  unfold degreeTwelveModelBFrontierState154 degreeTwelveModelBFlatFrontierState154
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState155 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (5, 9), (4, 7), (2, 8), (1, 11), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState155_eq_flat :
    degreeTwelveModelBFrontierState155 = degreeTwelveModelBFlatFrontierState155 := by
  unfold degreeTwelveModelBFrontierState155 degreeTwelveModelBFlatFrontierState155
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState156 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState156_eq_flat :
    degreeTwelveModelBFrontierState156 = degreeTwelveModelBFlatFrontierState156 := by
  unfold degreeTwelveModelBFrontierState156 degreeTwelveModelBFlatFrontierState156
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState157 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (7, 9), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState157_eq_flat :
    degreeTwelveModelBFrontierState157 = degreeTwelveModelBFlatFrontierState157 := by
  unfold degreeTwelveModelBFrontierState157 degreeTwelveModelBFlatFrontierState157
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState158 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (7, 10), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState158_eq_flat :
    degreeTwelveModelBFrontierState158 = degreeTwelveModelBFlatFrontierState158 := by
  unfold degreeTwelveModelBFrontierState158 degreeTwelveModelBFlatFrontierState158
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState159 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (7, 11), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState159_eq_flat :
    degreeTwelveModelBFrontierState159 = degreeTwelveModelBFlatFrontierState159 := by
  unfold degreeTwelveModelBFrontierState159 degreeTwelveModelBFlatFrontierState159
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState160 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 9), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState160_eq_flat :
    degreeTwelveModelBFrontierState160 = degreeTwelveModelBFlatFrontierState160 := by
  unfold degreeTwelveModelBFrontierState160 degreeTwelveModelBFlatFrontierState160
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState161 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 9), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState161_eq_flat :
    degreeTwelveModelBFrontierState161 = degreeTwelveModelBFlatFrontierState161 := by
  unfold degreeTwelveModelBFrontierState161 degreeTwelveModelBFlatFrontierState161
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState162 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 10), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState162_eq_flat :
    degreeTwelveModelBFrontierState162 = degreeTwelveModelBFlatFrontierState162 := by
  unfold degreeTwelveModelBFrontierState162 degreeTwelveModelBFlatFrontierState162
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState163 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 10), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState163_eq_flat :
    degreeTwelveModelBFrontierState163 = degreeTwelveModelBFlatFrontierState163 := by
  unfold degreeTwelveModelBFrontierState163 degreeTwelveModelBFlatFrontierState163
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState164 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 11), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState164_eq_flat :
    degreeTwelveModelBFrontierState164 = degreeTwelveModelBFlatFrontierState164 := by
  unfold degreeTwelveModelBFrontierState164 degreeTwelveModelBFlatFrontierState164
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState165 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 11), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState165_eq_flat :
    degreeTwelveModelBFrontierState165 = degreeTwelveModelBFlatFrontierState165 := by
  unfold degreeTwelveModelBFrontierState165 degreeTwelveModelBFlatFrontierState165
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState166 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState166_eq_flat :
    degreeTwelveModelBFrontierState166 = degreeTwelveModelBFlatFrontierState166 := by
  unfold degreeTwelveModelBFrontierState166 degreeTwelveModelBFlatFrontierState166
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState167 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (7, 9), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState167_eq_flat :
    degreeTwelveModelBFrontierState167 = degreeTwelveModelBFlatFrontierState167 := by
  unfold degreeTwelveModelBFrontierState167 degreeTwelveModelBFlatFrontierState167
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState168 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (7, 10), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState168_eq_flat :
    degreeTwelveModelBFrontierState168 = degreeTwelveModelBFlatFrontierState168 := by
  unfold degreeTwelveModelBFrontierState168 degreeTwelveModelBFlatFrontierState168
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState169 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (7, 11), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState169_eq_flat :
    degreeTwelveModelBFrontierState169 = degreeTwelveModelBFlatFrontierState169 := by
  unfold degreeTwelveModelBFrontierState169 degreeTwelveModelBFlatFrontierState169
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState170 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 9), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState170_eq_flat :
    degreeTwelveModelBFrontierState170 = degreeTwelveModelBFlatFrontierState170 := by
  unfold degreeTwelveModelBFrontierState170 degreeTwelveModelBFlatFrontierState170
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState171 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 9), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState171_eq_flat :
    degreeTwelveModelBFrontierState171 = degreeTwelveModelBFlatFrontierState171 := by
  unfold degreeTwelveModelBFrontierState171 degreeTwelveModelBFlatFrontierState171
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState172 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 10), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState172_eq_flat :
    degreeTwelveModelBFrontierState172 = degreeTwelveModelBFlatFrontierState172 := by
  unfold degreeTwelveModelBFrontierState172 degreeTwelveModelBFlatFrontierState172
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState173 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 10), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState173_eq_flat :
    degreeTwelveModelBFrontierState173 = degreeTwelveModelBFlatFrontierState173 := by
  unfold degreeTwelveModelBFrontierState173 degreeTwelveModelBFlatFrontierState173
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState174 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 11), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState174_eq_flat :
    degreeTwelveModelBFrontierState174 = degreeTwelveModelBFlatFrontierState174 := by
  unfold degreeTwelveModelBFrontierState174 degreeTwelveModelBFlatFrontierState174
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState175 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 11), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState175_eq_flat :
    degreeTwelveModelBFrontierState175 = degreeTwelveModelBFlatFrontierState175 := by
  unfold degreeTwelveModelBFrontierState175 degreeTwelveModelBFlatFrontierState175
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState176 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (5, 11), (3, 7), (2, 9), (1, 6), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState176_eq_flat :
    degreeTwelveModelBFrontierState176 = degreeTwelveModelBFlatFrontierState176 := by
  unfold degreeTwelveModelBFrontierState176 degreeTwelveModelBFlatFrontierState176
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState177 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (5, 9), (3, 7), (2, 10), (1, 6), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState177_eq_flat :
    degreeTwelveModelBFrontierState177 = degreeTwelveModelBFlatFrontierState177 := by
  unfold degreeTwelveModelBFrontierState177 degreeTwelveModelBFlatFrontierState177
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState178 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (5, 10), (3, 7), (2, 11), (1, 6), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState178_eq_flat :
    degreeTwelveModelBFrontierState178 = degreeTwelveModelBFlatFrontierState178 := by
  unfold degreeTwelveModelBFrontierState178 degreeTwelveModelBFlatFrontierState178
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState179 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (5, 11), (3, 8), (2, 9), (1, 7), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState179_eq_flat :
    degreeTwelveModelBFrontierState179 = degreeTwelveModelBFlatFrontierState179 := by
  unfold degreeTwelveModelBFrontierState179 degreeTwelveModelBFlatFrontierState179
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState180 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (5, 9), (3, 8), (2, 10), (1, 7), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState180_eq_flat :
    degreeTwelveModelBFrontierState180 = degreeTwelveModelBFlatFrontierState180 := by
  unfold degreeTwelveModelBFrontierState180 degreeTwelveModelBFlatFrontierState180
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState181 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (5, 10), (3, 8), (2, 11), (1, 7), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState181_eq_flat :
    degreeTwelveModelBFrontierState181 = degreeTwelveModelBFlatFrontierState181 := by
  unfold degreeTwelveModelBFrontierState181 degreeTwelveModelBFlatFrontierState181
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState182 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (5, 11), (3, 6), (2, 9), (1, 8), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState182_eq_flat :
    degreeTwelveModelBFrontierState182 = degreeTwelveModelBFlatFrontierState182 := by
  unfold degreeTwelveModelBFrontierState182 degreeTwelveModelBFlatFrontierState182
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState183 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (5, 9), (3, 6), (2, 10), (1, 8), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState183_eq_flat :
    degreeTwelveModelBFrontierState183 = degreeTwelveModelBFlatFrontierState183 := by
  unfold degreeTwelveModelBFrontierState183 degreeTwelveModelBFlatFrontierState183
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState184 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (5, 10), (3, 6), (2, 11), (1, 8), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState184_eq_flat :
    degreeTwelveModelBFrontierState184 = degreeTwelveModelBFlatFrontierState184 := by
  unfold degreeTwelveModelBFrontierState184 degreeTwelveModelBFlatFrontierState184
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState185 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (5, 8), (3, 10), (2, 6), (1, 9), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState185_eq_flat :
    degreeTwelveModelBFrontierState185 = degreeTwelveModelBFlatFrontierState185 := by
  unfold degreeTwelveModelBFrontierState185 degreeTwelveModelBFlatFrontierState185
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState186 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (5, 6), (3, 10), (2, 7), (1, 9), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState186_eq_flat :
    degreeTwelveModelBFrontierState186 = degreeTwelveModelBFlatFrontierState186 := by
  unfold degreeTwelveModelBFrontierState186 degreeTwelveModelBFlatFrontierState186
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState187 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (5, 7), (3, 10), (2, 8), (1, 9), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState187_eq_flat :
    degreeTwelveModelBFrontierState187 = degreeTwelveModelBFlatFrontierState187 := by
  unfold degreeTwelveModelBFrontierState187 degreeTwelveModelBFlatFrontierState187
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState188 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (5, 8), (3, 11), (2, 6), (1, 10), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState188_eq_flat :
    degreeTwelveModelBFrontierState188 = degreeTwelveModelBFlatFrontierState188 := by
  unfold degreeTwelveModelBFrontierState188 degreeTwelveModelBFlatFrontierState188
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState189 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (5, 6), (3, 11), (2, 7), (1, 10), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState189_eq_flat :
    degreeTwelveModelBFrontierState189 = degreeTwelveModelBFlatFrontierState189 := by
  unfold degreeTwelveModelBFrontierState189 degreeTwelveModelBFlatFrontierState189
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState190 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (5, 7), (3, 11), (2, 8), (1, 10), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState190_eq_flat :
    degreeTwelveModelBFrontierState190 = degreeTwelveModelBFlatFrontierState190 := by
  unfold degreeTwelveModelBFrontierState190 degreeTwelveModelBFlatFrontierState190
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState191 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (5, 8), (3, 9), (2, 6), (1, 11), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState191_eq_flat :
    degreeTwelveModelBFrontierState191 = degreeTwelveModelBFlatFrontierState191 := by
  unfold degreeTwelveModelBFrontierState191 degreeTwelveModelBFlatFrontierState191
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
