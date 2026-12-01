module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates01

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelAFlatFrontierState064 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (4, 5), (3, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState064_eq_flat :
    degreeTwelveModelAFrontierState064 = degreeTwelveModelAFlatFrontierState064 := by
  unfold degreeTwelveModelAFrontierState064 degreeTwelveModelAFlatFrontierState064
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState065 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (4, 5), (3, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState065_eq_flat :
    degreeTwelveModelAFrontierState065 = degreeTwelveModelAFlatFrontierState065 := by
  unfold degreeTwelveModelAFrontierState065 degreeTwelveModelAFlatFrontierState065
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState066 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (4, 5), (3, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState066_eq_flat :
    degreeTwelveModelAFrontierState066 = degreeTwelveModelAFlatFrontierState066 := by
  unfold degreeTwelveModelAFrontierState066 degreeTwelveModelAFlatFrontierState066
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState067 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (4, 5), (3, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState067_eq_flat :
    degreeTwelveModelAFrontierState067 = degreeTwelveModelAFlatFrontierState067 := by
  unfold degreeTwelveModelAFrontierState067 degreeTwelveModelAFlatFrontierState067
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState068 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState068_eq_flat :
    degreeTwelveModelAFrontierState068 = degreeTwelveModelAFlatFrontierState068 := by
  unfold degreeTwelveModelAFrontierState068 degreeTwelveModelAFlatFrontierState068
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState069 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (4, 5), (3, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState069_eq_flat :
    degreeTwelveModelAFrontierState069 = degreeTwelveModelAFlatFrontierState069 := by
  unfold degreeTwelveModelAFrontierState069 degreeTwelveModelAFlatFrontierState069
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState070 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (4, 5), (3, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState070_eq_flat :
    degreeTwelveModelAFrontierState070 = degreeTwelveModelAFlatFrontierState070 := by
  unfold degreeTwelveModelAFrontierState070 degreeTwelveModelAFlatFrontierState070
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState071 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (4, 5), (3, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState071_eq_flat :
    degreeTwelveModelAFrontierState071 = degreeTwelveModelAFlatFrontierState071 := by
  unfold degreeTwelveModelAFrontierState071 degreeTwelveModelAFlatFrontierState071
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState072 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (4, 5), (3, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState072_eq_flat :
    degreeTwelveModelAFrontierState072 = degreeTwelveModelAFlatFrontierState072 := by
  unfold degreeTwelveModelAFrontierState072 degreeTwelveModelAFlatFrontierState072
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState073 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (4, 5), (3, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState073_eq_flat :
    degreeTwelveModelAFrontierState073 = degreeTwelveModelAFlatFrontierState073 := by
  unfold degreeTwelveModelAFrontierState073 degreeTwelveModelAFlatFrontierState073
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState074 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (4, 5), (3, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState074_eq_flat :
    degreeTwelveModelAFrontierState074 = degreeTwelveModelAFlatFrontierState074 := by
  unfold degreeTwelveModelAFrontierState074 degreeTwelveModelAFlatFrontierState074
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState075 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState075_eq_flat :
    degreeTwelveModelAFrontierState075 = degreeTwelveModelAFlatFrontierState075 := by
  unfold degreeTwelveModelAFrontierState075 degreeTwelveModelAFlatFrontierState075
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState076 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (4, 5), (3, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState076_eq_flat :
    degreeTwelveModelAFrontierState076 = degreeTwelveModelAFlatFrontierState076 := by
  unfold degreeTwelveModelAFrontierState076 degreeTwelveModelAFlatFrontierState076
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState077 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (4, 5), (3, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState077_eq_flat :
    degreeTwelveModelAFrontierState077 = degreeTwelveModelAFlatFrontierState077 := by
  unfold degreeTwelveModelAFrontierState077 degreeTwelveModelAFlatFrontierState077
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState078 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (4, 5), (3, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState078_eq_flat :
    degreeTwelveModelAFrontierState078 = degreeTwelveModelAFlatFrontierState078 := by
  unfold degreeTwelveModelAFrontierState078 degreeTwelveModelAFlatFrontierState078
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState079 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (4, 5), (3, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState079_eq_flat :
    degreeTwelveModelAFrontierState079 = degreeTwelveModelAFlatFrontierState079 := by
  unfold degreeTwelveModelAFrontierState079 degreeTwelveModelAFlatFrontierState079
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState080 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (4, 5), (3, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState080_eq_flat :
    degreeTwelveModelAFrontierState080 = degreeTwelveModelAFlatFrontierState080 := by
  unfold degreeTwelveModelAFrontierState080 degreeTwelveModelAFlatFrontierState080
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState081 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (4, 5), (3, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState081_eq_flat :
    degreeTwelveModelAFrontierState081 = degreeTwelveModelAFlatFrontierState081 := by
  unfold degreeTwelveModelAFrontierState081 degreeTwelveModelAFlatFrontierState081
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState082 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState082_eq_flat :
    degreeTwelveModelAFrontierState082 = degreeTwelveModelAFlatFrontierState082 := by
  unfold degreeTwelveModelAFrontierState082 degreeTwelveModelAFlatFrontierState082
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState083 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState083_eq_flat :
    degreeTwelveModelAFrontierState083 = degreeTwelveModelAFlatFrontierState083 := by
  unfold degreeTwelveModelAFrontierState083 degreeTwelveModelAFlatFrontierState083
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState084 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState084_eq_flat :
    degreeTwelveModelAFrontierState084 = degreeTwelveModelAFlatFrontierState084 := by
  unfold degreeTwelveModelAFrontierState084 degreeTwelveModelAFlatFrontierState084
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState085 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState085_eq_flat :
    degreeTwelveModelAFrontierState085 = degreeTwelveModelAFlatFrontierState085 := by
  unfold degreeTwelveModelAFrontierState085 degreeTwelveModelAFlatFrontierState085
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState086 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState086_eq_flat :
    degreeTwelveModelAFrontierState086 = degreeTwelveModelAFlatFrontierState086 := by
  unfold degreeTwelveModelAFrontierState086 degreeTwelveModelAFlatFrontierState086
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState087 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState087_eq_flat :
    degreeTwelveModelAFrontierState087 = degreeTwelveModelAFlatFrontierState087 := by
  unfold degreeTwelveModelAFrontierState087 degreeTwelveModelAFlatFrontierState087
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState088 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState088_eq_flat :
    degreeTwelveModelAFrontierState088 = degreeTwelveModelAFlatFrontierState088 := by
  unfold degreeTwelveModelAFrontierState088 degreeTwelveModelAFlatFrontierState088
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState089 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState089_eq_flat :
    degreeTwelveModelAFrontierState089 = degreeTwelveModelAFlatFrontierState089 := by
  unfold degreeTwelveModelAFrontierState089 degreeTwelveModelAFlatFrontierState089
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState090 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState090_eq_flat :
    degreeTwelveModelAFrontierState090 = degreeTwelveModelAFlatFrontierState090 := by
  unfold degreeTwelveModelAFrontierState090 degreeTwelveModelAFlatFrontierState090
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState091 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (2, 4), (1, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState091_eq_flat :
    degreeTwelveModelAFrontierState091 = degreeTwelveModelAFlatFrontierState091 := by
  unfold degreeTwelveModelAFrontierState091 degreeTwelveModelAFlatFrontierState091
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState092 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState092_eq_flat :
    degreeTwelveModelAFrontierState092 = degreeTwelveModelAFlatFrontierState092 := by
  unfold degreeTwelveModelAFrontierState092 degreeTwelveModelAFlatFrontierState092
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState093 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState093_eq_flat :
    degreeTwelveModelAFrontierState093 = degreeTwelveModelAFlatFrontierState093 := by
  unfold degreeTwelveModelAFrontierState093 degreeTwelveModelAFlatFrontierState093
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState094 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState094_eq_flat :
    degreeTwelveModelAFrontierState094 = degreeTwelveModelAFlatFrontierState094 := by
  unfold degreeTwelveModelAFrontierState094 degreeTwelveModelAFlatFrontierState094
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState095 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState095_eq_flat :
    degreeTwelveModelAFrontierState095 = degreeTwelveModelAFlatFrontierState095 := by
  unfold degreeTwelveModelAFrontierState095 degreeTwelveModelAFlatFrontierState095
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState096 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState096_eq_flat :
    degreeTwelveModelAFrontierState096 = degreeTwelveModelAFlatFrontierState096 := by
  unfold degreeTwelveModelAFrontierState096 degreeTwelveModelAFlatFrontierState096
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState097 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState097_eq_flat :
    degreeTwelveModelAFrontierState097 = degreeTwelveModelAFlatFrontierState097 := by
  unfold degreeTwelveModelAFrontierState097 degreeTwelveModelAFlatFrontierState097
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState098 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState098_eq_flat :
    degreeTwelveModelAFrontierState098 = degreeTwelveModelAFlatFrontierState098 := by
  unfold degreeTwelveModelAFrontierState098 degreeTwelveModelAFlatFrontierState098
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState099 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState099_eq_flat :
    degreeTwelveModelAFrontierState099 = degreeTwelveModelAFlatFrontierState099 := by
  unfold degreeTwelveModelAFrontierState099 degreeTwelveModelAFlatFrontierState099
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState100 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState100_eq_flat :
    degreeTwelveModelAFrontierState100 = degreeTwelveModelAFlatFrontierState100 := by
  unfold degreeTwelveModelAFrontierState100 degreeTwelveModelAFlatFrontierState100
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState101 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (2, 5), (1, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState101_eq_flat :
    degreeTwelveModelAFrontierState101 = degreeTwelveModelAFlatFrontierState101 := by
  unfold degreeTwelveModelAFrontierState101 degreeTwelveModelAFlatFrontierState101
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState102 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState102_eq_flat :
    degreeTwelveModelAFrontierState102 = degreeTwelveModelAFlatFrontierState102 := by
  unfold degreeTwelveModelAFrontierState102 degreeTwelveModelAFlatFrontierState102
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState103 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState103_eq_flat :
    degreeTwelveModelAFrontierState103 = degreeTwelveModelAFlatFrontierState103 := by
  unfold degreeTwelveModelAFrontierState103 degreeTwelveModelAFlatFrontierState103
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState104 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState104_eq_flat :
    degreeTwelveModelAFrontierState104 = degreeTwelveModelAFlatFrontierState104 := by
  unfold degreeTwelveModelAFrontierState104 degreeTwelveModelAFlatFrontierState104
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState105 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState105_eq_flat :
    degreeTwelveModelAFrontierState105 = degreeTwelveModelAFlatFrontierState105 := by
  unfold degreeTwelveModelAFrontierState105 degreeTwelveModelAFlatFrontierState105
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState106 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState106_eq_flat :
    degreeTwelveModelAFrontierState106 = degreeTwelveModelAFlatFrontierState106 := by
  unfold degreeTwelveModelAFrontierState106 degreeTwelveModelAFlatFrontierState106
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState107 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState107_eq_flat :
    degreeTwelveModelAFrontierState107 = degreeTwelveModelAFlatFrontierState107 := by
  unfold degreeTwelveModelAFrontierState107 degreeTwelveModelAFlatFrontierState107
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState108 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState108_eq_flat :
    degreeTwelveModelAFrontierState108 = degreeTwelveModelAFlatFrontierState108 := by
  unfold degreeTwelveModelAFrontierState108 degreeTwelveModelAFlatFrontierState108
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState109 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState109_eq_flat :
    degreeTwelveModelAFrontierState109 = degreeTwelveModelAFlatFrontierState109 := by
  unfold degreeTwelveModelAFrontierState109 degreeTwelveModelAFlatFrontierState109
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState110 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState110_eq_flat :
    degreeTwelveModelAFrontierState110 = degreeTwelveModelAFlatFrontierState110 := by
  unfold degreeTwelveModelAFrontierState110 degreeTwelveModelAFlatFrontierState110
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState111 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (2, 3), (1, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState111_eq_flat :
    degreeTwelveModelAFrontierState111 = degreeTwelveModelAFlatFrontierState111 := by
  unfold degreeTwelveModelAFrontierState111 degreeTwelveModelAFlatFrontierState111
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState112 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState112_eq_flat :
    degreeTwelveModelAFrontierState112 = degreeTwelveModelAFlatFrontierState112 := by
  unfold degreeTwelveModelAFrontierState112 degreeTwelveModelAFlatFrontierState112
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState113 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 4), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState113_eq_flat :
    degreeTwelveModelAFrontierState113 = degreeTwelveModelAFlatFrontierState113 := by
  unfold degreeTwelveModelAFrontierState113 degreeTwelveModelAFlatFrontierState113
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState114 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 4), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState114_eq_flat :
    degreeTwelveModelAFrontierState114 = degreeTwelveModelAFlatFrontierState114 := by
  unfold degreeTwelveModelAFrontierState114 degreeTwelveModelAFlatFrontierState114
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState115 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 4), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState115_eq_flat :
    degreeTwelveModelAFrontierState115 = degreeTwelveModelAFlatFrontierState115 := by
  unfold degreeTwelveModelAFrontierState115 degreeTwelveModelAFlatFrontierState115
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState116 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 5), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState116_eq_flat :
    degreeTwelveModelAFrontierState116 = degreeTwelveModelAFlatFrontierState116 := by
  unfold degreeTwelveModelAFrontierState116 degreeTwelveModelAFlatFrontierState116
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState117 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 5), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState117_eq_flat :
    degreeTwelveModelAFrontierState117 = degreeTwelveModelAFlatFrontierState117 := by
  unfold degreeTwelveModelAFrontierState117 degreeTwelveModelAFlatFrontierState117
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState118 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 5), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState118_eq_flat :
    degreeTwelveModelAFrontierState118 = degreeTwelveModelAFlatFrontierState118 := by
  unfold degreeTwelveModelAFrontierState118 degreeTwelveModelAFlatFrontierState118
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState119 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 9), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState119_eq_flat :
    degreeTwelveModelAFrontierState119 = degreeTwelveModelAFlatFrontierState119 := by
  unfold degreeTwelveModelAFrontierState119 degreeTwelveModelAFlatFrontierState119
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState120 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 10), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState120_eq_flat :
    degreeTwelveModelAFrontierState120 = degreeTwelveModelAFlatFrontierState120 := by
  unfold degreeTwelveModelAFrontierState120 degreeTwelveModelAFlatFrontierState120
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState121 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 11), (2, 7), (1, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState121_eq_flat :
    degreeTwelveModelAFrontierState121 = degreeTwelveModelAFlatFrontierState121 := by
  unfold degreeTwelveModelAFrontierState121 degreeTwelveModelAFlatFrontierState121
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState122 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState122_eq_flat :
    degreeTwelveModelAFrontierState122 = degreeTwelveModelAFlatFrontierState122 := by
  unfold degreeTwelveModelAFrontierState122 degreeTwelveModelAFlatFrontierState122
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState123 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 4), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState123_eq_flat :
    degreeTwelveModelAFrontierState123 = degreeTwelveModelAFlatFrontierState123 := by
  unfold degreeTwelveModelAFrontierState123 degreeTwelveModelAFlatFrontierState123
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState124 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 4), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState124_eq_flat :
    degreeTwelveModelAFrontierState124 = degreeTwelveModelAFlatFrontierState124 := by
  unfold degreeTwelveModelAFrontierState124 degreeTwelveModelAFlatFrontierState124
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState125 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 4), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState125_eq_flat :
    degreeTwelveModelAFrontierState125 = degreeTwelveModelAFlatFrontierState125 := by
  unfold degreeTwelveModelAFrontierState125 degreeTwelveModelAFlatFrontierState125
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState126 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 5), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState126_eq_flat :
    degreeTwelveModelAFrontierState126 = degreeTwelveModelAFlatFrontierState126 := by
  unfold degreeTwelveModelAFrontierState126 degreeTwelveModelAFlatFrontierState126
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState127 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 5), (2, 8), (1, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState127_eq_flat :
    degreeTwelveModelAFrontierState127 = degreeTwelveModelAFlatFrontierState127 := by
  unfold degreeTwelveModelAFrontierState127 degreeTwelveModelAFlatFrontierState127
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
