module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates03

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelBFlatFrontierState192 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (5, 6), (3, 9), (2, 7), (1, 11), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState192_eq_flat :
    degreeTwelveModelBFrontierState192 = degreeTwelveModelBFlatFrontierState192 := by
  unfold degreeTwelveModelBFrontierState192 degreeTwelveModelBFlatFrontierState192
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState193 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (5, 7), (3, 9), (2, 8), (1, 11), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState193_eq_flat :
    degreeTwelveModelBFrontierState193 = degreeTwelveModelBFlatFrontierState193 := by
  unfold degreeTwelveModelBFrontierState193 degreeTwelveModelBFlatFrontierState193
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState194 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState194_eq_flat :
    degreeTwelveModelBFrontierState194 = degreeTwelveModelBFlatFrontierState194 := by
  unfold degreeTwelveModelBFrontierState194 degreeTwelveModelBFlatFrontierState194
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState195 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (7, 9), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState195_eq_flat :
    degreeTwelveModelBFrontierState195 = degreeTwelveModelBFlatFrontierState195 := by
  unfold degreeTwelveModelBFrontierState195 degreeTwelveModelBFlatFrontierState195
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState196 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (7, 10), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState196_eq_flat :
    degreeTwelveModelBFrontierState196 = degreeTwelveModelBFlatFrontierState196 := by
  unfold degreeTwelveModelBFrontierState196 degreeTwelveModelBFlatFrontierState196
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState197 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (7, 11), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState197_eq_flat :
    degreeTwelveModelBFrontierState197 = degreeTwelveModelBFlatFrontierState197 := by
  unfold degreeTwelveModelBFrontierState197 degreeTwelveModelBFlatFrontierState197
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState198 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 9), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState198_eq_flat :
    degreeTwelveModelBFrontierState198 = degreeTwelveModelBFlatFrontierState198 := by
  unfold degreeTwelveModelBFrontierState198 degreeTwelveModelBFlatFrontierState198
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState199 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 9), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState199_eq_flat :
    degreeTwelveModelBFrontierState199 = degreeTwelveModelBFlatFrontierState199 := by
  unfold degreeTwelveModelBFrontierState199 degreeTwelveModelBFlatFrontierState199
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState200 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 10), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState200_eq_flat :
    degreeTwelveModelBFrontierState200 = degreeTwelveModelBFlatFrontierState200 := by
  unfold degreeTwelveModelBFrontierState200 degreeTwelveModelBFlatFrontierState200
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState201 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 10), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState201_eq_flat :
    degreeTwelveModelBFrontierState201 = degreeTwelveModelBFlatFrontierState201 := by
  unfold degreeTwelveModelBFrontierState201 degreeTwelveModelBFlatFrontierState201
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState202 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 11), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState202_eq_flat :
    degreeTwelveModelBFrontierState202 = degreeTwelveModelBFlatFrontierState202 := by
  unfold degreeTwelveModelBFrontierState202 degreeTwelveModelBFlatFrontierState202
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState203 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 11), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState203_eq_flat :
    degreeTwelveModelBFrontierState203 = degreeTwelveModelBFlatFrontierState203 := by
  unfold degreeTwelveModelBFrontierState203 degreeTwelveModelBFlatFrontierState203
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState204 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState204_eq_flat :
    degreeTwelveModelBFrontierState204 = degreeTwelveModelBFlatFrontierState204 := by
  unfold degreeTwelveModelBFrontierState204 degreeTwelveModelBFlatFrontierState204
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState205 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (7, 9), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState205_eq_flat :
    degreeTwelveModelBFrontierState205 = degreeTwelveModelBFlatFrontierState205 := by
  unfold degreeTwelveModelBFrontierState205 degreeTwelveModelBFlatFrontierState205
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState206 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (7, 10), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState206_eq_flat :
    degreeTwelveModelBFrontierState206 = degreeTwelveModelBFlatFrontierState206 := by
  unfold degreeTwelveModelBFrontierState206 degreeTwelveModelBFlatFrontierState206
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState207 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (7, 11), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState207_eq_flat :
    degreeTwelveModelBFrontierState207 = degreeTwelveModelBFlatFrontierState207 := by
  unfold degreeTwelveModelBFrontierState207 degreeTwelveModelBFlatFrontierState207
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState208 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 9), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState208_eq_flat :
    degreeTwelveModelBFrontierState208 = degreeTwelveModelBFlatFrontierState208 := by
  unfold degreeTwelveModelBFrontierState208 degreeTwelveModelBFlatFrontierState208
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState209 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 9), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState209_eq_flat :
    degreeTwelveModelBFrontierState209 = degreeTwelveModelBFlatFrontierState209 := by
  unfold degreeTwelveModelBFrontierState209 degreeTwelveModelBFlatFrontierState209
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState210 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 10), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState210_eq_flat :
    degreeTwelveModelBFrontierState210 = degreeTwelveModelBFlatFrontierState210 := by
  unfold degreeTwelveModelBFrontierState210 degreeTwelveModelBFlatFrontierState210
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState211 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 10), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState211_eq_flat :
    degreeTwelveModelBFrontierState211 = degreeTwelveModelBFlatFrontierState211 := by
  unfold degreeTwelveModelBFrontierState211 degreeTwelveModelBFlatFrontierState211
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState212 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 11), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState212_eq_flat :
    degreeTwelveModelBFrontierState212 = degreeTwelveModelBFlatFrontierState212 := by
  unfold degreeTwelveModelBFrontierState212 degreeTwelveModelBFlatFrontierState212
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState213 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 11), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState213_eq_flat :
    degreeTwelveModelBFrontierState213 = degreeTwelveModelBFlatFrontierState213 := by
  unfold degreeTwelveModelBFrontierState213 degreeTwelveModelBFlatFrontierState213
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState214 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (4, 7), (3, 11), (2, 9), (1, 6), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState214_eq_flat :
    degreeTwelveModelBFrontierState214 = degreeTwelveModelBFlatFrontierState214 := by
  unfold degreeTwelveModelBFrontierState214 degreeTwelveModelBFlatFrontierState214
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState215 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (4, 7), (3, 9), (2, 10), (1, 6), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState215_eq_flat :
    degreeTwelveModelBFrontierState215 = degreeTwelveModelBFlatFrontierState215 := by
  unfold degreeTwelveModelBFrontierState215 degreeTwelveModelBFlatFrontierState215
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState216 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (4, 7), (3, 10), (2, 11), (1, 6), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState216_eq_flat :
    degreeTwelveModelBFrontierState216 = degreeTwelveModelBFlatFrontierState216 := by
  unfold degreeTwelveModelBFrontierState216 degreeTwelveModelBFlatFrontierState216
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState217 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (4, 8), (3, 11), (2, 9), (1, 7), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState217_eq_flat :
    degreeTwelveModelBFrontierState217 = degreeTwelveModelBFlatFrontierState217 := by
  unfold degreeTwelveModelBFrontierState217 degreeTwelveModelBFlatFrontierState217
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState218 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (4, 8), (3, 9), (2, 10), (1, 7), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState218_eq_flat :
    degreeTwelveModelBFrontierState218 = degreeTwelveModelBFlatFrontierState218 := by
  unfold degreeTwelveModelBFrontierState218 degreeTwelveModelBFlatFrontierState218
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState219 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (4, 8), (3, 10), (2, 11), (1, 7), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState219_eq_flat :
    degreeTwelveModelBFrontierState219 = degreeTwelveModelBFlatFrontierState219 := by
  unfold degreeTwelveModelBFrontierState219 degreeTwelveModelBFlatFrontierState219
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState220 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (4, 6), (3, 11), (2, 9), (1, 8), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState220_eq_flat :
    degreeTwelveModelBFrontierState220 = degreeTwelveModelBFlatFrontierState220 := by
  unfold degreeTwelveModelBFrontierState220 degreeTwelveModelBFlatFrontierState220
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState221 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (4, 6), (3, 9), (2, 10), (1, 8), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState221_eq_flat :
    degreeTwelveModelBFrontierState221 = degreeTwelveModelBFlatFrontierState221 := by
  unfold degreeTwelveModelBFrontierState221 degreeTwelveModelBFlatFrontierState221
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState222 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (4, 6), (3, 10), (2, 11), (1, 8), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState222_eq_flat :
    degreeTwelveModelBFrontierState222 = degreeTwelveModelBFlatFrontierState222 := by
  unfold degreeTwelveModelBFrontierState222 degreeTwelveModelBFlatFrontierState222
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState223 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (4, 10), (3, 8), (2, 6), (1, 9), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState223_eq_flat :
    degreeTwelveModelBFrontierState223 = degreeTwelveModelBFlatFrontierState223 := by
  unfold degreeTwelveModelBFrontierState223 degreeTwelveModelBFlatFrontierState223
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState224 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (4, 10), (3, 6), (2, 7), (1, 9), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState224_eq_flat :
    degreeTwelveModelBFrontierState224 = degreeTwelveModelBFlatFrontierState224 := by
  unfold degreeTwelveModelBFrontierState224 degreeTwelveModelBFlatFrontierState224
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState225 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (4, 10), (3, 7), (2, 8), (1, 9), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState225_eq_flat :
    degreeTwelveModelBFrontierState225 = degreeTwelveModelBFlatFrontierState225 := by
  unfold degreeTwelveModelBFrontierState225 degreeTwelveModelBFlatFrontierState225
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState226 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (4, 11), (3, 8), (2, 6), (1, 10), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState226_eq_flat :
    degreeTwelveModelBFrontierState226 = degreeTwelveModelBFlatFrontierState226 := by
  unfold degreeTwelveModelBFrontierState226 degreeTwelveModelBFlatFrontierState226
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState227 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (4, 11), (3, 6), (2, 7), (1, 10), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState227_eq_flat :
    degreeTwelveModelBFrontierState227 = degreeTwelveModelBFlatFrontierState227 := by
  unfold degreeTwelveModelBFrontierState227 degreeTwelveModelBFlatFrontierState227
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState228 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (4, 11), (3, 7), (2, 8), (1, 10), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState228_eq_flat :
    degreeTwelveModelBFrontierState228 = degreeTwelveModelBFlatFrontierState228 := by
  unfold degreeTwelveModelBFrontierState228 degreeTwelveModelBFlatFrontierState228
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState229 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (4, 9), (3, 8), (2, 6), (1, 11), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState229_eq_flat :
    degreeTwelveModelBFrontierState229 = degreeTwelveModelBFlatFrontierState229 := by
  unfold degreeTwelveModelBFrontierState229 degreeTwelveModelBFlatFrontierState229
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState230 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (4, 9), (3, 6), (2, 7), (1, 11), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState230_eq_flat :
    degreeTwelveModelBFrontierState230 = degreeTwelveModelBFlatFrontierState230 := by
  unfold degreeTwelveModelBFrontierState230 degreeTwelveModelBFlatFrontierState230
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState231 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (4, 9), (3, 7), (2, 8), (1, 11), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState231_eq_flat :
    degreeTwelveModelBFrontierState231 = degreeTwelveModelBFlatFrontierState231 := by
  unfold degreeTwelveModelBFrontierState231 degreeTwelveModelBFlatFrontierState231
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState232 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState232_eq_flat :
    degreeTwelveModelBFrontierState232 = degreeTwelveModelBFlatFrontierState232 := by
  unfold degreeTwelveModelBFrontierState232 degreeTwelveModelBFlatFrontierState232
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState233 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (4, 9), (2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState233_eq_flat :
    degreeTwelveModelBFrontierState233 = degreeTwelveModelBFlatFrontierState233 := by
  unfold degreeTwelveModelBFrontierState233 degreeTwelveModelBFlatFrontierState233
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState234 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (4, 10), (2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState234_eq_flat :
    degreeTwelveModelBFrontierState234 = degreeTwelveModelBFlatFrontierState234 := by
  unfold degreeTwelveModelBFrontierState234 degreeTwelveModelBFlatFrontierState234
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState235 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (4, 11), (2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState235_eq_flat :
    degreeTwelveModelBFrontierState235 = degreeTwelveModelBFlatFrontierState235 := by
  unfold degreeTwelveModelBFrontierState235 degreeTwelveModelBFlatFrontierState235
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState236 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 9), (2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState236_eq_flat :
    degreeTwelveModelBFrontierState236 = degreeTwelveModelBFlatFrontierState236 := by
  unfold degreeTwelveModelBFrontierState236 degreeTwelveModelBFlatFrontierState236
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState237 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 9), (2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState237_eq_flat :
    degreeTwelveModelBFrontierState237 = degreeTwelveModelBFlatFrontierState237 := by
  unfold degreeTwelveModelBFrontierState237 degreeTwelveModelBFlatFrontierState237
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState238 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 10), (2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState238_eq_flat :
    degreeTwelveModelBFrontierState238 = degreeTwelveModelBFlatFrontierState238 := by
  unfold degreeTwelveModelBFrontierState238 degreeTwelveModelBFlatFrontierState238
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState239 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 10), (2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState239_eq_flat :
    degreeTwelveModelBFrontierState239 = degreeTwelveModelBFlatFrontierState239 := by
  unfold degreeTwelveModelBFrontierState239 degreeTwelveModelBFlatFrontierState239
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState240 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 11), (2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState240_eq_flat :
    degreeTwelveModelBFrontierState240 = degreeTwelveModelBFlatFrontierState240 := by
  unfold degreeTwelveModelBFrontierState240 degreeTwelveModelBFlatFrontierState240
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState241 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 11), (2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState241_eq_flat :
    degreeTwelveModelBFrontierState241 = degreeTwelveModelBFlatFrontierState241 := by
  unfold degreeTwelveModelBFrontierState241 degreeTwelveModelBFlatFrontierState241
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState242 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (5, 10), (4, 8), (2, 9), (1, 3), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState242_eq_flat :
    degreeTwelveModelBFrontierState242 = degreeTwelveModelBFlatFrontierState242 := by
  unfold degreeTwelveModelBFrontierState242 degreeTwelveModelBFlatFrontierState242
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState243 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (5, 11), (4, 8), (2, 10), (1, 3), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState243_eq_flat :
    degreeTwelveModelBFrontierState243 = degreeTwelveModelBFlatFrontierState243 := by
  unfold degreeTwelveModelBFrontierState243 degreeTwelveModelBFlatFrontierState243
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState244 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (5, 9), (4, 8), (2, 11), (1, 3), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState244_eq_flat :
    degreeTwelveModelBFrontierState244 = degreeTwelveModelBFlatFrontierState244 := by
  unfold degreeTwelveModelBFrontierState244 degreeTwelveModelBFlatFrontierState244
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState245 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (5, 8), (3, 10), (2, 9), (1, 4), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState245_eq_flat :
    degreeTwelveModelBFrontierState245 = degreeTwelveModelBFlatFrontierState245 := by
  unfold degreeTwelveModelBFrontierState245 degreeTwelveModelBFlatFrontierState245
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState246 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (5, 8), (3, 11), (2, 10), (1, 4), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState246_eq_flat :
    degreeTwelveModelBFrontierState246 = degreeTwelveModelBFlatFrontierState246 := by
  unfold degreeTwelveModelBFrontierState246 degreeTwelveModelBFlatFrontierState246
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState247 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (5, 8), (3, 9), (2, 11), (1, 4), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState247_eq_flat :
    degreeTwelveModelBFrontierState247 = degreeTwelveModelBFlatFrontierState247 := by
  unfold degreeTwelveModelBFrontierState247 degreeTwelveModelBFlatFrontierState247
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState248 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (4, 10), (3, 8), (2, 9), (1, 5), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState248_eq_flat :
    degreeTwelveModelBFrontierState248 = degreeTwelveModelBFlatFrontierState248 := by
  unfold degreeTwelveModelBFrontierState248 degreeTwelveModelBFlatFrontierState248
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState249 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (4, 11), (3, 8), (2, 10), (1, 5), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState249_eq_flat :
    degreeTwelveModelBFrontierState249 = degreeTwelveModelBFlatFrontierState249 := by
  unfold degreeTwelveModelBFrontierState249 degreeTwelveModelBFlatFrontierState249
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState250 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (4, 9), (3, 8), (2, 11), (1, 5), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState250_eq_flat :
    degreeTwelveModelBFrontierState250 = degreeTwelveModelBFlatFrontierState250 := by
  unfold degreeTwelveModelBFrontierState250 degreeTwelveModelBFlatFrontierState250
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState251 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 7), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState251_eq_flat :
    degreeTwelveModelBFrontierState251 = degreeTwelveModelBFlatFrontierState251 := by
  unfold degreeTwelveModelBFrontierState251 degreeTwelveModelBFlatFrontierState251
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState252 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (4, 9), (1, 7), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState252_eq_flat :
    degreeTwelveModelBFrontierState252 = degreeTwelveModelBFlatFrontierState252 := by
  unfold degreeTwelveModelBFrontierState252 degreeTwelveModelBFlatFrontierState252
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState253 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (4, 10), (1, 7), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState253_eq_flat :
    degreeTwelveModelBFrontierState253 = degreeTwelveModelBFlatFrontierState253 := by
  unfold degreeTwelveModelBFrontierState253 degreeTwelveModelBFlatFrontierState253
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState254 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (4, 11), (1, 7), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState254_eq_flat :
    degreeTwelveModelBFrontierState254 = degreeTwelveModelBFlatFrontierState254 := by
  unfold degreeTwelveModelBFrontierState254 degreeTwelveModelBFlatFrontierState254
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState255 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 9), (1, 7), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState255_eq_flat :
    degreeTwelveModelBFrontierState255 = degreeTwelveModelBFlatFrontierState255 := by
  unfold degreeTwelveModelBFrontierState255 degreeTwelveModelBFlatFrontierState255
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
