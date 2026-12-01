module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates01

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelBFlatFrontierState064 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 10), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState064_eq_flat :
    degreeTwelveModelBFrontierState064 = degreeTwelveModelBFlatFrontierState064 := by
  unfold degreeTwelveModelBFrontierState064 degreeTwelveModelBFlatFrontierState064
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState065 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 10), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState065_eq_flat :
    degreeTwelveModelBFrontierState065 = degreeTwelveModelBFlatFrontierState065 := by
  unfold degreeTwelveModelBFrontierState065 degreeTwelveModelBFlatFrontierState065
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState066 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 11), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState066_eq_flat :
    degreeTwelveModelBFrontierState066 = degreeTwelveModelBFlatFrontierState066 := by
  unfold degreeTwelveModelBFrontierState066 degreeTwelveModelBFlatFrontierState066
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState067 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 11), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState067_eq_flat :
    degreeTwelveModelBFrontierState067 = degreeTwelveModelBFlatFrontierState067 := by
  unfold degreeTwelveModelBFrontierState067 degreeTwelveModelBFlatFrontierState067
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState068 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState068_eq_flat :
    degreeTwelveModelBFrontierState068 = degreeTwelveModelBFlatFrontierState068 := by
  unfold degreeTwelveModelBFrontierState068 degreeTwelveModelBFlatFrontierState068
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState069 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (4, 9), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState069_eq_flat :
    degreeTwelveModelBFrontierState069 = degreeTwelveModelBFlatFrontierState069 := by
  unfold degreeTwelveModelBFrontierState069 degreeTwelveModelBFlatFrontierState069
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState070 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (4, 10), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState070_eq_flat :
    degreeTwelveModelBFrontierState070 = degreeTwelveModelBFlatFrontierState070 := by
  unfold degreeTwelveModelBFrontierState070 degreeTwelveModelBFlatFrontierState070
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState071 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (4, 11), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState071_eq_flat :
    degreeTwelveModelBFrontierState071 = degreeTwelveModelBFlatFrontierState071 := by
  unfold degreeTwelveModelBFrontierState071 degreeTwelveModelBFlatFrontierState071
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState072 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 9), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState072_eq_flat :
    degreeTwelveModelBFrontierState072 = degreeTwelveModelBFlatFrontierState072 := by
  unfold degreeTwelveModelBFrontierState072 degreeTwelveModelBFlatFrontierState072
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState073 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 9), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState073_eq_flat :
    degreeTwelveModelBFrontierState073 = degreeTwelveModelBFlatFrontierState073 := by
  unfold degreeTwelveModelBFrontierState073 degreeTwelveModelBFlatFrontierState073
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState074 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 10), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState074_eq_flat :
    degreeTwelveModelBFrontierState074 = degreeTwelveModelBFlatFrontierState074 := by
  unfold degreeTwelveModelBFrontierState074 degreeTwelveModelBFlatFrontierState074
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState075 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 10), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState075_eq_flat :
    degreeTwelveModelBFrontierState075 = degreeTwelveModelBFlatFrontierState075 := by
  unfold degreeTwelveModelBFrontierState075 degreeTwelveModelBFlatFrontierState075
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState076 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 11), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState076_eq_flat :
    degreeTwelveModelBFrontierState076 = degreeTwelveModelBFlatFrontierState076 := by
  unfold degreeTwelveModelBFrontierState076 degreeTwelveModelBFlatFrontierState076
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState077 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 11), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState077_eq_flat :
    degreeTwelveModelBFrontierState077 = degreeTwelveModelBFlatFrontierState077 := by
  unfold degreeTwelveModelBFrontierState077 degreeTwelveModelBFlatFrontierState077
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState078 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState078_eq_flat :
    degreeTwelveModelBFrontierState078 = degreeTwelveModelBFlatFrontierState078 := by
  unfold degreeTwelveModelBFrontierState078 degreeTwelveModelBFlatFrontierState078
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState079 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (4, 9), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState079_eq_flat :
    degreeTwelveModelBFrontierState079 = degreeTwelveModelBFlatFrontierState079 := by
  unfold degreeTwelveModelBFrontierState079 degreeTwelveModelBFlatFrontierState079
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState080 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (4, 10), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState080_eq_flat :
    degreeTwelveModelBFrontierState080 = degreeTwelveModelBFlatFrontierState080 := by
  unfold degreeTwelveModelBFrontierState080 degreeTwelveModelBFlatFrontierState080
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState081 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (4, 11), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState081_eq_flat :
    degreeTwelveModelBFrontierState081 = degreeTwelveModelBFlatFrontierState081 := by
  unfold degreeTwelveModelBFrontierState081 degreeTwelveModelBFlatFrontierState081
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState082 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 9), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState082_eq_flat :
    degreeTwelveModelBFrontierState082 = degreeTwelveModelBFlatFrontierState082 := by
  unfold degreeTwelveModelBFrontierState082 degreeTwelveModelBFlatFrontierState082
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState083 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 9), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState083_eq_flat :
    degreeTwelveModelBFrontierState083 = degreeTwelveModelBFlatFrontierState083 := by
  unfold degreeTwelveModelBFrontierState083 degreeTwelveModelBFlatFrontierState083
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState084 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 10), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState084_eq_flat :
    degreeTwelveModelBFrontierState084 = degreeTwelveModelBFlatFrontierState084 := by
  unfold degreeTwelveModelBFrontierState084 degreeTwelveModelBFlatFrontierState084
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState085 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 10), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState085_eq_flat :
    degreeTwelveModelBFrontierState085 = degreeTwelveModelBFlatFrontierState085 := by
  unfold degreeTwelveModelBFrontierState085 degreeTwelveModelBFlatFrontierState085
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState086 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 11), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState086_eq_flat :
    degreeTwelveModelBFrontierState086 = degreeTwelveModelBFlatFrontierState086 := by
  unfold degreeTwelveModelBFrontierState086 degreeTwelveModelBFlatFrontierState086
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState087 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 11), (2, 6), (1, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState087_eq_flat :
    degreeTwelveModelBFrontierState087 = degreeTwelveModelBFlatFrontierState087 := by
  unfold degreeTwelveModelBFrontierState087 degreeTwelveModelBFlatFrontierState087
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState088 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 10), (1, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState088_eq_flat :
    degreeTwelveModelBFrontierState088 = degreeTwelveModelBFlatFrontierState088 := by
  unfold degreeTwelveModelBFrontierState088 degreeTwelveModelBFlatFrontierState088
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState089 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (2, 10), (1, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState089_eq_flat :
    degreeTwelveModelBFrontierState089 = degreeTwelveModelBFlatFrontierState089 := by
  unfold degreeTwelveModelBFrontierState089 degreeTwelveModelBFlatFrontierState089
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState090 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (2, 10), (1, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState090_eq_flat :
    degreeTwelveModelBFrontierState090 = degreeTwelveModelBFlatFrontierState090 := by
  unfold degreeTwelveModelBFrontierState090 degreeTwelveModelBFlatFrontierState090
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState091 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (2, 10), (1, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState091_eq_flat :
    degreeTwelveModelBFrontierState091 = degreeTwelveModelBFlatFrontierState091 := by
  unfold degreeTwelveModelBFrontierState091 degreeTwelveModelBFlatFrontierState091
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState092 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6), (2, 10), (1, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState092_eq_flat :
    degreeTwelveModelBFrontierState092 = degreeTwelveModelBFlatFrontierState092 := by
  unfold degreeTwelveModelBFrontierState092 degreeTwelveModelBFlatFrontierState092
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState093 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6), (2, 10), (1, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState093_eq_flat :
    degreeTwelveModelBFrontierState093 = degreeTwelveModelBFlatFrontierState093 := by
  unfold degreeTwelveModelBFrontierState093 degreeTwelveModelBFlatFrontierState093
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState094 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7), (2, 10), (1, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState094_eq_flat :
    degreeTwelveModelBFrontierState094 = degreeTwelveModelBFlatFrontierState094 := by
  unfold degreeTwelveModelBFrontierState094 degreeTwelveModelBFlatFrontierState094
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState095 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7), (2, 10), (1, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState095_eq_flat :
    degreeTwelveModelBFrontierState095 = degreeTwelveModelBFlatFrontierState095 := by
  unfold degreeTwelveModelBFrontierState095 degreeTwelveModelBFlatFrontierState095
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState096 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8), (2, 10), (1, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState096_eq_flat :
    degreeTwelveModelBFrontierState096 = degreeTwelveModelBFlatFrontierState096 := by
  unfold degreeTwelveModelBFrontierState096 degreeTwelveModelBFlatFrontierState096
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState097 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8), (2, 10), (1, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState097_eq_flat :
    degreeTwelveModelBFrontierState097 = degreeTwelveModelBFlatFrontierState097 := by
  unfold degreeTwelveModelBFrontierState097 degreeTwelveModelBFlatFrontierState097
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState098 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 11), (1, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState098_eq_flat :
    degreeTwelveModelBFrontierState098 = degreeTwelveModelBFlatFrontierState098 := by
  unfold degreeTwelveModelBFrontierState098 degreeTwelveModelBFlatFrontierState098
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState099 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (2, 11), (1, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState099_eq_flat :
    degreeTwelveModelBFrontierState099 = degreeTwelveModelBFlatFrontierState099 := by
  unfold degreeTwelveModelBFrontierState099 degreeTwelveModelBFlatFrontierState099
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState100 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (2, 11), (1, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState100_eq_flat :
    degreeTwelveModelBFrontierState100 = degreeTwelveModelBFlatFrontierState100 := by
  unfold degreeTwelveModelBFrontierState100 degreeTwelveModelBFlatFrontierState100
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState101 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (2, 11), (1, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState101_eq_flat :
    degreeTwelveModelBFrontierState101 = degreeTwelveModelBFlatFrontierState101 := by
  unfold degreeTwelveModelBFrontierState101 degreeTwelveModelBFlatFrontierState101
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState102 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6), (2, 11), (1, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState102_eq_flat :
    degreeTwelveModelBFrontierState102 = degreeTwelveModelBFlatFrontierState102 := by
  unfold degreeTwelveModelBFrontierState102 degreeTwelveModelBFlatFrontierState102
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState103 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6), (2, 11), (1, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState103_eq_flat :
    degreeTwelveModelBFrontierState103 = degreeTwelveModelBFlatFrontierState103 := by
  unfold degreeTwelveModelBFrontierState103 degreeTwelveModelBFlatFrontierState103
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState104 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7), (2, 11), (1, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState104_eq_flat :
    degreeTwelveModelBFrontierState104 = degreeTwelveModelBFlatFrontierState104 := by
  unfold degreeTwelveModelBFrontierState104 degreeTwelveModelBFlatFrontierState104
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState105 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7), (2, 11), (1, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState105_eq_flat :
    degreeTwelveModelBFrontierState105 = degreeTwelveModelBFlatFrontierState105 := by
  unfold degreeTwelveModelBFrontierState105 degreeTwelveModelBFlatFrontierState105
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState106 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8), (2, 11), (1, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState106_eq_flat :
    degreeTwelveModelBFrontierState106 = degreeTwelveModelBFlatFrontierState106 := by
  unfold degreeTwelveModelBFrontierState106 degreeTwelveModelBFlatFrontierState106
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState107 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8), (2, 11), (1, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState107_eq_flat :
    degreeTwelveModelBFrontierState107 = degreeTwelveModelBFlatFrontierState107 := by
  unfold degreeTwelveModelBFrontierState107 degreeTwelveModelBFlatFrontierState107
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState108 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 9), (1, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState108_eq_flat :
    degreeTwelveModelBFrontierState108 = degreeTwelveModelBFlatFrontierState108 := by
  unfold degreeTwelveModelBFrontierState108 degreeTwelveModelBFlatFrontierState108
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState109 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (2, 9), (1, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState109_eq_flat :
    degreeTwelveModelBFrontierState109 = degreeTwelveModelBFlatFrontierState109 := by
  unfold degreeTwelveModelBFrontierState109 degreeTwelveModelBFlatFrontierState109
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState110 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (2, 9), (1, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState110_eq_flat :
    degreeTwelveModelBFrontierState110 = degreeTwelveModelBFlatFrontierState110 := by
  unfold degreeTwelveModelBFrontierState110 degreeTwelveModelBFlatFrontierState110
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState111 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (2, 9), (1, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState111_eq_flat :
    degreeTwelveModelBFrontierState111 = degreeTwelveModelBFlatFrontierState111 := by
  unfold degreeTwelveModelBFrontierState111 degreeTwelveModelBFlatFrontierState111
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState112 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6), (2, 9), (1, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState112_eq_flat :
    degreeTwelveModelBFrontierState112 = degreeTwelveModelBFlatFrontierState112 := by
  unfold degreeTwelveModelBFrontierState112 degreeTwelveModelBFlatFrontierState112
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState113 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6), (2, 9), (1, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState113_eq_flat :
    degreeTwelveModelBFrontierState113 = degreeTwelveModelBFlatFrontierState113 := by
  unfold degreeTwelveModelBFrontierState113 degreeTwelveModelBFlatFrontierState113
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState114 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7), (2, 9), (1, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState114_eq_flat :
    degreeTwelveModelBFrontierState114 = degreeTwelveModelBFlatFrontierState114 := by
  unfold degreeTwelveModelBFrontierState114 degreeTwelveModelBFlatFrontierState114
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState115 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7), (2, 9), (1, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState115_eq_flat :
    degreeTwelveModelBFrontierState115 = degreeTwelveModelBFlatFrontierState115 := by
  unfold degreeTwelveModelBFrontierState115 degreeTwelveModelBFlatFrontierState115
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState116 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8), (2, 9), (1, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState116_eq_flat :
    degreeTwelveModelBFrontierState116 = degreeTwelveModelBFlatFrontierState116 := by
  unfold degreeTwelveModelBFrontierState116 degreeTwelveModelBFlatFrontierState116
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState117 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8), (2, 9), (1, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState117_eq_flat :
    degreeTwelveModelBFrontierState117 = degreeTwelveModelBFlatFrontierState117 := by
  unfold degreeTwelveModelBFrontierState117 degreeTwelveModelBFlatFrontierState117
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState118 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState118_eq_flat :
    degreeTwelveModelBFrontierState118 = degreeTwelveModelBFlatFrontierState118 := by
  unfold degreeTwelveModelBFrontierState118 degreeTwelveModelBFlatFrontierState118
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState119 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (7, 9), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState119_eq_flat :
    degreeTwelveModelBFrontierState119 = degreeTwelveModelBFlatFrontierState119 := by
  unfold degreeTwelveModelBFrontierState119 degreeTwelveModelBFlatFrontierState119
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState120 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (7, 10), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState120_eq_flat :
    degreeTwelveModelBFrontierState120 = degreeTwelveModelBFlatFrontierState120 := by
  unfold degreeTwelveModelBFrontierState120 degreeTwelveModelBFlatFrontierState120
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState121 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (7, 11), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState121_eq_flat :
    degreeTwelveModelBFrontierState121 = degreeTwelveModelBFlatFrontierState121 := by
  unfold degreeTwelveModelBFrontierState121 degreeTwelveModelBFlatFrontierState121
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState122 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 9), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState122_eq_flat :
    degreeTwelveModelBFrontierState122 = degreeTwelveModelBFlatFrontierState122 := by
  unfold degreeTwelveModelBFrontierState122 degreeTwelveModelBFlatFrontierState122
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState123 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 9), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState123_eq_flat :
    degreeTwelveModelBFrontierState123 = degreeTwelveModelBFlatFrontierState123 := by
  unfold degreeTwelveModelBFrontierState123 degreeTwelveModelBFlatFrontierState123
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState124 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 10), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState124_eq_flat :
    degreeTwelveModelBFrontierState124 = degreeTwelveModelBFlatFrontierState124 := by
  unfold degreeTwelveModelBFrontierState124 degreeTwelveModelBFlatFrontierState124
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState125 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 10), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState125_eq_flat :
    degreeTwelveModelBFrontierState125 = degreeTwelveModelBFlatFrontierState125 := by
  unfold degreeTwelveModelBFrontierState125 degreeTwelveModelBFlatFrontierState125
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState126 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 11), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState126_eq_flat :
    degreeTwelveModelBFrontierState126 = degreeTwelveModelBFlatFrontierState126 := by
  unfold degreeTwelveModelBFrontierState126 degreeTwelveModelBFlatFrontierState126
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState127 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 11), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState127_eq_flat :
    degreeTwelveModelBFrontierState127 = degreeTwelveModelBFlatFrontierState127 := by
  unfold degreeTwelveModelBFrontierState127 degreeTwelveModelBFlatFrontierState127
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
