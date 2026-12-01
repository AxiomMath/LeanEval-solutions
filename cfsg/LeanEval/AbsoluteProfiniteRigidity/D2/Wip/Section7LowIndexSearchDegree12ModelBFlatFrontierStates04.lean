module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates04

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelBFlatFrontierState256 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 9), (1, 7), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState256_eq_flat :
    degreeTwelveModelBFrontierState256 = degreeTwelveModelBFlatFrontierState256 := by
  unfold degreeTwelveModelBFrontierState256 degreeTwelveModelBFlatFrontierState256
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState257 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 10), (1, 7), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState257_eq_flat :
    degreeTwelveModelBFrontierState257 = degreeTwelveModelBFlatFrontierState257 := by
  unfold degreeTwelveModelBFrontierState257 degreeTwelveModelBFlatFrontierState257
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState258 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 10), (1, 7), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState258_eq_flat :
    degreeTwelveModelBFrontierState258 = degreeTwelveModelBFlatFrontierState258 := by
  unfold degreeTwelveModelBFrontierState258 degreeTwelveModelBFlatFrontierState258
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState259 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 11), (1, 7), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState259_eq_flat :
    degreeTwelveModelBFrontierState259 = degreeTwelveModelBFlatFrontierState259 := by
  unfold degreeTwelveModelBFrontierState259 degreeTwelveModelBFlatFrontierState259
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState260 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 11), (1, 7), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState260_eq_flat :
    degreeTwelveModelBFrontierState260 = degreeTwelveModelBFlatFrontierState260 := by
  unfold degreeTwelveModelBFrontierState260 degreeTwelveModelBFlatFrontierState260
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState261 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (5, 7), (4, 11), (2, 3), (1, 9), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState261_eq_flat :
    degreeTwelveModelBFrontierState261 = degreeTwelveModelBFlatFrontierState261 := by
  unfold degreeTwelveModelBFrontierState261 degreeTwelveModelBFlatFrontierState261
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState262 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (5, 11), (3, 7), (2, 4), (1, 9), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState262_eq_flat :
    degreeTwelveModelBFrontierState262 = degreeTwelveModelBFlatFrontierState262 := by
  unfold degreeTwelveModelBFrontierState262 degreeTwelveModelBFlatFrontierState262
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState263 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (4, 7), (3, 11), (2, 5), (1, 9), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState263_eq_flat :
    degreeTwelveModelBFrontierState263 = degreeTwelveModelBFlatFrontierState263 := by
  unfold degreeTwelveModelBFrontierState263 degreeTwelveModelBFlatFrontierState263
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState264 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (5, 7), (4, 9), (2, 3), (1, 10), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState264_eq_flat :
    degreeTwelveModelBFrontierState264 = degreeTwelveModelBFlatFrontierState264 := by
  unfold degreeTwelveModelBFrontierState264 degreeTwelveModelBFlatFrontierState264
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState265 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (5, 9), (3, 7), (2, 4), (1, 10), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState265_eq_flat :
    degreeTwelveModelBFrontierState265 = degreeTwelveModelBFlatFrontierState265 := by
  unfold degreeTwelveModelBFrontierState265 degreeTwelveModelBFlatFrontierState265
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState266 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (4, 7), (3, 9), (2, 5), (1, 10), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState266_eq_flat :
    degreeTwelveModelBFrontierState266 = degreeTwelveModelBFlatFrontierState266 := by
  unfold degreeTwelveModelBFrontierState266 degreeTwelveModelBFlatFrontierState266
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState267 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (5, 7), (4, 10), (2, 3), (1, 11), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState267_eq_flat :
    degreeTwelveModelBFrontierState267 = degreeTwelveModelBFlatFrontierState267 := by
  unfold degreeTwelveModelBFrontierState267 degreeTwelveModelBFlatFrontierState267
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState268 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (5, 10), (3, 7), (2, 4), (1, 11), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState268_eq_flat :
    degreeTwelveModelBFrontierState268 = degreeTwelveModelBFlatFrontierState268 := by
  unfold degreeTwelveModelBFrontierState268 degreeTwelveModelBFlatFrontierState268
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState269 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (4, 7), (3, 10), (2, 5), (1, 11), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState269_eq_flat :
    degreeTwelveModelBFrontierState269 = degreeTwelveModelBFlatFrontierState269 := by
  unfold degreeTwelveModelBFrontierState269 degreeTwelveModelBFlatFrontierState269
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState270 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 6), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState270_eq_flat :
    degreeTwelveModelBFrontierState270 = degreeTwelveModelBFlatFrontierState270 := by
  unfold degreeTwelveModelBFrontierState270 degreeTwelveModelBFlatFrontierState270
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState271 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (4, 9), (2, 6), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState271_eq_flat :
    degreeTwelveModelBFrontierState271 = degreeTwelveModelBFlatFrontierState271 := by
  unfold degreeTwelveModelBFrontierState271 degreeTwelveModelBFlatFrontierState271
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState272 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (4, 10), (2, 6), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState272_eq_flat :
    degreeTwelveModelBFrontierState272 = degreeTwelveModelBFlatFrontierState272 := by
  unfold degreeTwelveModelBFrontierState272 degreeTwelveModelBFlatFrontierState272
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState273 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (4, 11), (2, 6), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState273_eq_flat :
    degreeTwelveModelBFrontierState273 = degreeTwelveModelBFlatFrontierState273 := by
  unfold degreeTwelveModelBFrontierState273 degreeTwelveModelBFlatFrontierState273
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState274 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 9), (2, 6), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState274_eq_flat :
    degreeTwelveModelBFrontierState274 = degreeTwelveModelBFlatFrontierState274 := by
  unfold degreeTwelveModelBFrontierState274 degreeTwelveModelBFlatFrontierState274
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState275 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 9), (2, 6), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState275_eq_flat :
    degreeTwelveModelBFrontierState275 = degreeTwelveModelBFlatFrontierState275 := by
  unfold degreeTwelveModelBFrontierState275 degreeTwelveModelBFlatFrontierState275
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState276 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 10), (2, 6), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState276_eq_flat :
    degreeTwelveModelBFrontierState276 = degreeTwelveModelBFlatFrontierState276 := by
  unfold degreeTwelveModelBFrontierState276 degreeTwelveModelBFlatFrontierState276
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState277 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 10), (2, 6), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState277_eq_flat :
    degreeTwelveModelBFrontierState277 = degreeTwelveModelBFlatFrontierState277 := by
  unfold degreeTwelveModelBFrontierState277 degreeTwelveModelBFlatFrontierState277
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState278 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 11), (2, 6), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState278_eq_flat :
    degreeTwelveModelBFrontierState278 = degreeTwelveModelBFlatFrontierState278 := by
  unfold degreeTwelveModelBFrontierState278 degreeTwelveModelBFlatFrontierState278
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState279 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 11), (2, 6), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState279_eq_flat :
    degreeTwelveModelBFrontierState279 = degreeTwelveModelBFlatFrontierState279 := by
  unfold degreeTwelveModelBFrontierState279 degreeTwelveModelBFlatFrontierState279
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState280 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (5, 10), (4, 6), (2, 9), (1, 3), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState280_eq_flat :
    degreeTwelveModelBFrontierState280 = degreeTwelveModelBFlatFrontierState280 := by
  unfold degreeTwelveModelBFrontierState280 degreeTwelveModelBFlatFrontierState280
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState281 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (5, 11), (4, 6), (2, 10), (1, 3), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState281_eq_flat :
    degreeTwelveModelBFrontierState281 = degreeTwelveModelBFlatFrontierState281 := by
  unfold degreeTwelveModelBFrontierState281 degreeTwelveModelBFlatFrontierState281
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState282 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (5, 9), (4, 6), (2, 11), (1, 3), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState282_eq_flat :
    degreeTwelveModelBFrontierState282 = degreeTwelveModelBFlatFrontierState282 := by
  unfold degreeTwelveModelBFrontierState282 degreeTwelveModelBFlatFrontierState282
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState283 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (5, 6), (3, 10), (2, 9), (1, 4), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState283_eq_flat :
    degreeTwelveModelBFrontierState283 = degreeTwelveModelBFlatFrontierState283 := by
  unfold degreeTwelveModelBFrontierState283 degreeTwelveModelBFlatFrontierState283
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState284 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (5, 6), (3, 11), (2, 10), (1, 4), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState284_eq_flat :
    degreeTwelveModelBFrontierState284 = degreeTwelveModelBFlatFrontierState284 := by
  unfold degreeTwelveModelBFrontierState284 degreeTwelveModelBFlatFrontierState284
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState285 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (5, 6), (3, 9), (2, 11), (1, 4), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState285_eq_flat :
    degreeTwelveModelBFrontierState285 = degreeTwelveModelBFlatFrontierState285 := by
  unfold degreeTwelveModelBFrontierState285 degreeTwelveModelBFlatFrontierState285
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState286 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (4, 10), (3, 6), (2, 9), (1, 5), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState286_eq_flat :
    degreeTwelveModelBFrontierState286 = degreeTwelveModelBFlatFrontierState286 := by
  unfold degreeTwelveModelBFrontierState286 degreeTwelveModelBFlatFrontierState286
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState287 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (4, 11), (3, 6), (2, 10), (1, 5), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState287_eq_flat :
    degreeTwelveModelBFrontierState287 = degreeTwelveModelBFlatFrontierState287 := by
  unfold degreeTwelveModelBFrontierState287 degreeTwelveModelBFlatFrontierState287
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState288 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (4, 9), (3, 6), (2, 11), (1, 5), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState288_eq_flat :
    degreeTwelveModelBFrontierState288 = degreeTwelveModelBFlatFrontierState288 := by
  unfold degreeTwelveModelBFrontierState288 degreeTwelveModelBFlatFrontierState288
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState289 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 8), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState289_eq_flat :
    degreeTwelveModelBFrontierState289 = degreeTwelveModelBFlatFrontierState289 := by
  unfold degreeTwelveModelBFrontierState289 degreeTwelveModelBFlatFrontierState289
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState290 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (4, 9), (1, 8), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState290_eq_flat :
    degreeTwelveModelBFrontierState290 = degreeTwelveModelBFlatFrontierState290 := by
  unfold degreeTwelveModelBFrontierState290 degreeTwelveModelBFlatFrontierState290
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState291 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (4, 10), (1, 8), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState291_eq_flat :
    degreeTwelveModelBFrontierState291 = degreeTwelveModelBFlatFrontierState291 := by
  unfold degreeTwelveModelBFrontierState291 degreeTwelveModelBFlatFrontierState291
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState292 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (4, 11), (1, 8), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState292_eq_flat :
    degreeTwelveModelBFrontierState292 = degreeTwelveModelBFlatFrontierState292 := by
  unfold degreeTwelveModelBFrontierState292 degreeTwelveModelBFlatFrontierState292
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState293 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 9), (1, 8), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState293_eq_flat :
    degreeTwelveModelBFrontierState293 = degreeTwelveModelBFlatFrontierState293 := by
  unfold degreeTwelveModelBFrontierState293 degreeTwelveModelBFlatFrontierState293
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState294 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 9), (1, 8), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState294_eq_flat :
    degreeTwelveModelBFrontierState294 = degreeTwelveModelBFlatFrontierState294 := by
  unfold degreeTwelveModelBFrontierState294 degreeTwelveModelBFlatFrontierState294
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState295 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 10), (1, 8), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState295_eq_flat :
    degreeTwelveModelBFrontierState295 = degreeTwelveModelBFlatFrontierState295 := by
  unfold degreeTwelveModelBFrontierState295 degreeTwelveModelBFlatFrontierState295
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState296 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 10), (1, 8), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState296_eq_flat :
    degreeTwelveModelBFrontierState296 = degreeTwelveModelBFlatFrontierState296 := by
  unfold degreeTwelveModelBFrontierState296 degreeTwelveModelBFlatFrontierState296
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState297 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 11), (1, 8), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState297_eq_flat :
    degreeTwelveModelBFrontierState297 = degreeTwelveModelBFlatFrontierState297 := by
  unfold degreeTwelveModelBFrontierState297 degreeTwelveModelBFlatFrontierState297
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState298 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 11), (1, 8), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState298_eq_flat :
    degreeTwelveModelBFrontierState298 = degreeTwelveModelBFlatFrontierState298 := by
  unfold degreeTwelveModelBFrontierState298 degreeTwelveModelBFlatFrontierState298
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState299 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (5, 8), (4, 11), (2, 3), (1, 9), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState299_eq_flat :
    degreeTwelveModelBFrontierState299 = degreeTwelveModelBFlatFrontierState299 := by
  unfold degreeTwelveModelBFrontierState299 degreeTwelveModelBFlatFrontierState299
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState300 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (5, 11), (3, 8), (2, 4), (1, 9), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState300_eq_flat :
    degreeTwelveModelBFrontierState300 = degreeTwelveModelBFlatFrontierState300 := by
  unfold degreeTwelveModelBFrontierState300 degreeTwelveModelBFlatFrontierState300
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState301 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (4, 8), (3, 11), (2, 5), (1, 9), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState301_eq_flat :
    degreeTwelveModelBFrontierState301 = degreeTwelveModelBFlatFrontierState301 := by
  unfold degreeTwelveModelBFrontierState301 degreeTwelveModelBFlatFrontierState301
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState302 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (5, 8), (4, 9), (2, 3), (1, 10), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState302_eq_flat :
    degreeTwelveModelBFrontierState302 = degreeTwelveModelBFlatFrontierState302 := by
  unfold degreeTwelveModelBFrontierState302 degreeTwelveModelBFlatFrontierState302
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState303 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (5, 9), (3, 8), (2, 4), (1, 10), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState303_eq_flat :
    degreeTwelveModelBFrontierState303 = degreeTwelveModelBFlatFrontierState303 := by
  unfold degreeTwelveModelBFrontierState303 degreeTwelveModelBFlatFrontierState303
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState304 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (4, 8), (3, 9), (2, 5), (1, 10), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState304_eq_flat :
    degreeTwelveModelBFrontierState304 = degreeTwelveModelBFlatFrontierState304 := by
  unfold degreeTwelveModelBFrontierState304 degreeTwelveModelBFlatFrontierState304
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState305 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (5, 8), (4, 10), (2, 3), (1, 11), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState305_eq_flat :
    degreeTwelveModelBFrontierState305 = degreeTwelveModelBFlatFrontierState305 := by
  unfold degreeTwelveModelBFrontierState305 degreeTwelveModelBFlatFrontierState305
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState306 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (5, 10), (3, 8), (2, 4), (1, 11), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState306_eq_flat :
    degreeTwelveModelBFrontierState306 = degreeTwelveModelBFlatFrontierState306 := by
  unfold degreeTwelveModelBFrontierState306 degreeTwelveModelBFlatFrontierState306
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState307 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (4, 8), (3, 10), (2, 5), (1, 11), (0, 7)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState307_eq_flat :
    degreeTwelveModelBFrontierState307 = degreeTwelveModelBFlatFrontierState307 := by
  unfold degreeTwelveModelBFrontierState307 degreeTwelveModelBFlatFrontierState307
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState308 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 7), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState308_eq_flat :
    degreeTwelveModelBFrontierState308 = degreeTwelveModelBFlatFrontierState308 := by
  unfold degreeTwelveModelBFrontierState308 degreeTwelveModelBFlatFrontierState308
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState309 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (4, 9), (2, 7), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState309_eq_flat :
    degreeTwelveModelBFrontierState309 = degreeTwelveModelBFlatFrontierState309 := by
  unfold degreeTwelveModelBFrontierState309 degreeTwelveModelBFlatFrontierState309
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState310 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (4, 10), (2, 7), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState310_eq_flat :
    degreeTwelveModelBFrontierState310 = degreeTwelveModelBFlatFrontierState310 := by
  unfold degreeTwelveModelBFrontierState310 degreeTwelveModelBFlatFrontierState310
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState311 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (4, 11), (2, 7), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState311_eq_flat :
    degreeTwelveModelBFrontierState311 = degreeTwelveModelBFlatFrontierState311 := by
  unfold degreeTwelveModelBFrontierState311 degreeTwelveModelBFlatFrontierState311
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState312 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 9), (2, 7), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState312_eq_flat :
    degreeTwelveModelBFrontierState312 = degreeTwelveModelBFlatFrontierState312 := by
  unfold degreeTwelveModelBFrontierState312 degreeTwelveModelBFlatFrontierState312
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState313 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 9), (2, 7), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState313_eq_flat :
    degreeTwelveModelBFrontierState313 = degreeTwelveModelBFlatFrontierState313 := by
  unfold degreeTwelveModelBFrontierState313 degreeTwelveModelBFlatFrontierState313
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState314 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 10), (2, 7), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState314_eq_flat :
    degreeTwelveModelBFrontierState314 = degreeTwelveModelBFlatFrontierState314 := by
  unfold degreeTwelveModelBFrontierState314 degreeTwelveModelBFlatFrontierState314
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState315 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 10), (2, 7), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState315_eq_flat :
    degreeTwelveModelBFrontierState315 = degreeTwelveModelBFlatFrontierState315 := by
  unfold degreeTwelveModelBFrontierState315 degreeTwelveModelBFlatFrontierState315
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState316 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 11), (2, 7), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState316_eq_flat :
    degreeTwelveModelBFrontierState316 = degreeTwelveModelBFlatFrontierState316 := by
  unfold degreeTwelveModelBFrontierState316 degreeTwelveModelBFlatFrontierState316
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState317 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 11), (2, 7), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState317_eq_flat :
    degreeTwelveModelBFrontierState317 = degreeTwelveModelBFlatFrontierState317 := by
  unfold degreeTwelveModelBFrontierState317 degreeTwelveModelBFlatFrontierState317
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState318 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (5, 10), (4, 7), (2, 9), (1, 3), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState318_eq_flat :
    degreeTwelveModelBFrontierState318 = degreeTwelveModelBFlatFrontierState318 := by
  unfold degreeTwelveModelBFrontierState318 degreeTwelveModelBFlatFrontierState318
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState319 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (5, 11), (4, 7), (2, 10), (1, 3), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState319_eq_flat :
    degreeTwelveModelBFrontierState319 = degreeTwelveModelBFlatFrontierState319 := by
  unfold degreeTwelveModelBFrontierState319 degreeTwelveModelBFlatFrontierState319
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
