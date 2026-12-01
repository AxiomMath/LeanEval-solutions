module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates04

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelAFlatFrontierState256 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (4, 5), (3, 9), (2, 11), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState256_eq_flat :
    degreeTwelveModelAFrontierState256 = degreeTwelveModelAFlatFrontierState256 := by
  unfold degreeTwelveModelAFrontierState256 degreeTwelveModelAFlatFrontierState256
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState257 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (4, 5), (3, 9), (2, 11), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState257_eq_flat :
    degreeTwelveModelAFrontierState257 = degreeTwelveModelAFlatFrontierState257 := by
  unfold degreeTwelveModelAFrontierState257 degreeTwelveModelAFlatFrontierState257
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState258 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 10), (2, 11), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState258_eq_flat :
    degreeTwelveModelAFrontierState258 = degreeTwelveModelAFlatFrontierState258 := by
  unfold degreeTwelveModelAFrontierState258 degreeTwelveModelAFlatFrontierState258
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState259 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (4, 5), (3, 10), (2, 11), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState259_eq_flat :
    degreeTwelveModelAFrontierState259 = degreeTwelveModelAFlatFrontierState259 := by
  unfold degreeTwelveModelAFrontierState259 degreeTwelveModelAFlatFrontierState259
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState260 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (4, 5), (3, 10), (2, 11), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState260_eq_flat :
    degreeTwelveModelAFrontierState260 = degreeTwelveModelAFlatFrontierState260 := by
  unfold degreeTwelveModelAFrontierState260 degreeTwelveModelAFlatFrontierState260
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState261 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (4, 5), (3, 10), (2, 11), (0, 1)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState261_eq_flat :
    degreeTwelveModelAFrontierState261 = degreeTwelveModelAFlatFrontierState261 := by
  unfold degreeTwelveModelAFrontierState261 degreeTwelveModelAFlatFrontierState261
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState262 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState262_eq_flat :
    degreeTwelveModelAFrontierState262 = degreeTwelveModelAFlatFrontierState262 := by
  unfold degreeTwelveModelAFrontierState262 degreeTwelveModelAFlatFrontierState262
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState263 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState263_eq_flat :
    degreeTwelveModelAFrontierState263 = degreeTwelveModelAFlatFrontierState263 := by
  unfold degreeTwelveModelAFrontierState263 degreeTwelveModelAFlatFrontierState263
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState264 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState264_eq_flat :
    degreeTwelveModelAFrontierState264 = degreeTwelveModelAFlatFrontierState264 := by
  unfold degreeTwelveModelAFrontierState264 degreeTwelveModelAFlatFrontierState264
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState265 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState265_eq_flat :
    degreeTwelveModelAFrontierState265 = degreeTwelveModelAFlatFrontierState265 := by
  unfold degreeTwelveModelAFrontierState265 degreeTwelveModelAFlatFrontierState265
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState266 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState266_eq_flat :
    degreeTwelveModelAFrontierState266 = degreeTwelveModelAFlatFrontierState266 := by
  unfold degreeTwelveModelAFrontierState266 degreeTwelveModelAFlatFrontierState266
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState267 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState267_eq_flat :
    degreeTwelveModelAFrontierState267 = degreeTwelveModelAFlatFrontierState267 := by
  unfold degreeTwelveModelAFrontierState267 degreeTwelveModelAFlatFrontierState267
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState268 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState268_eq_flat :
    degreeTwelveModelAFrontierState268 = degreeTwelveModelAFlatFrontierState268 := by
  unfold degreeTwelveModelAFrontierState268 degreeTwelveModelAFlatFrontierState268
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState269 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState269_eq_flat :
    degreeTwelveModelAFrontierState269 = degreeTwelveModelAFlatFrontierState269 := by
  unfold degreeTwelveModelAFrontierState269 degreeTwelveModelAFlatFrontierState269
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState270 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState270_eq_flat :
    degreeTwelveModelAFrontierState270 = degreeTwelveModelAFlatFrontierState270 := by
  unfold degreeTwelveModelAFrontierState270 degreeTwelveModelAFlatFrontierState270
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState271 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState271_eq_flat :
    degreeTwelveModelAFrontierState271 = degreeTwelveModelAFlatFrontierState271 := by
  unfold degreeTwelveModelAFrontierState271 degreeTwelveModelAFlatFrontierState271
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState272 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 4), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState272_eq_flat :
    degreeTwelveModelAFrontierState272 = degreeTwelveModelAFlatFrontierState272 := by
  unfold degreeTwelveModelAFrontierState272 degreeTwelveModelAFlatFrontierState272
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState273 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (5, 10), (3, 4), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState273_eq_flat :
    degreeTwelveModelAFrontierState273 = degreeTwelveModelAFlatFrontierState273 := by
  unfold degreeTwelveModelAFrontierState273 degreeTwelveModelAFlatFrontierState273
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState274 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (5, 10), (3, 4), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState274_eq_flat :
    degreeTwelveModelAFrontierState274 = degreeTwelveModelAFlatFrontierState274 := by
  unfold degreeTwelveModelAFrontierState274 degreeTwelveModelAFlatFrontierState274
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState275 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (5, 10), (3, 4), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState275_eq_flat :
    degreeTwelveModelAFrontierState275 = degreeTwelveModelAFlatFrontierState275 := by
  unfold degreeTwelveModelAFrontierState275 degreeTwelveModelAFlatFrontierState275
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState276 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 4), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState276_eq_flat :
    degreeTwelveModelAFrontierState276 = degreeTwelveModelAFlatFrontierState276 := by
  unfold degreeTwelveModelAFrontierState276 degreeTwelveModelAFlatFrontierState276
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState277 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (5, 11), (3, 4), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState277_eq_flat :
    degreeTwelveModelAFrontierState277 = degreeTwelveModelAFlatFrontierState277 := by
  unfold degreeTwelveModelAFrontierState277 degreeTwelveModelAFlatFrontierState277
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState278 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (5, 11), (3, 4), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState278_eq_flat :
    degreeTwelveModelAFrontierState278 = degreeTwelveModelAFlatFrontierState278 := by
  unfold degreeTwelveModelAFrontierState278 degreeTwelveModelAFlatFrontierState278
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState279 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (5, 11), (3, 4), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState279_eq_flat :
    degreeTwelveModelAFrontierState279 = degreeTwelveModelAFlatFrontierState279 := by
  unfold degreeTwelveModelAFrontierState279 degreeTwelveModelAFlatFrontierState279
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState280 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 5), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState280_eq_flat :
    degreeTwelveModelAFrontierState280 = degreeTwelveModelAFlatFrontierState280 := by
  unfold degreeTwelveModelAFrontierState280 degreeTwelveModelAFlatFrontierState280
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState281 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (4, 10), (3, 5), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState281_eq_flat :
    degreeTwelveModelAFrontierState281 = degreeTwelveModelAFlatFrontierState281 := by
  unfold degreeTwelveModelAFrontierState281 degreeTwelveModelAFlatFrontierState281
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState282 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (4, 10), (3, 5), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState282_eq_flat :
    degreeTwelveModelAFrontierState282 = degreeTwelveModelAFlatFrontierState282 := by
  unfold degreeTwelveModelAFrontierState282 degreeTwelveModelAFlatFrontierState282
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState283 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (4, 10), (3, 5), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState283_eq_flat :
    degreeTwelveModelAFrontierState283 = degreeTwelveModelAFlatFrontierState283 := by
  unfold degreeTwelveModelAFrontierState283 degreeTwelveModelAFlatFrontierState283
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState284 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 5), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState284_eq_flat :
    degreeTwelveModelAFrontierState284 = degreeTwelveModelAFlatFrontierState284 := by
  unfold degreeTwelveModelAFrontierState284 degreeTwelveModelAFlatFrontierState284
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState285 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (4, 11), (3, 5), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState285_eq_flat :
    degreeTwelveModelAFrontierState285 = degreeTwelveModelAFlatFrontierState285 := by
  unfold degreeTwelveModelAFrontierState285 degreeTwelveModelAFlatFrontierState285
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState286 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (4, 11), (3, 5), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState286_eq_flat :
    degreeTwelveModelAFrontierState286 = degreeTwelveModelAFlatFrontierState286 := by
  unfold degreeTwelveModelAFrontierState286 degreeTwelveModelAFlatFrontierState286
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState287 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (4, 11), (3, 5), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState287_eq_flat :
    degreeTwelveModelAFrontierState287 = degreeTwelveModelAFlatFrontierState287 := by
  unfold degreeTwelveModelAFrontierState287 degreeTwelveModelAFlatFrontierState287
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState288 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState288_eq_flat :
    degreeTwelveModelAFrontierState288 = degreeTwelveModelAFlatFrontierState288 := by
  unfold degreeTwelveModelAFrontierState288 degreeTwelveModelAFlatFrontierState288
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState289 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState289_eq_flat :
    degreeTwelveModelAFrontierState289 = degreeTwelveModelAFlatFrontierState289 := by
  unfold degreeTwelveModelAFrontierState289 degreeTwelveModelAFlatFrontierState289
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState290 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState290_eq_flat :
    degreeTwelveModelAFrontierState290 = degreeTwelveModelAFlatFrontierState290 := by
  unfold degreeTwelveModelAFrontierState290 degreeTwelveModelAFlatFrontierState290
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState291 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState291_eq_flat :
    degreeTwelveModelAFrontierState291 = degreeTwelveModelAFlatFrontierState291 := by
  unfold degreeTwelveModelAFrontierState291 degreeTwelveModelAFlatFrontierState291
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState292 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState292_eq_flat :
    degreeTwelveModelAFrontierState292 = degreeTwelveModelAFlatFrontierState292 := by
  unfold degreeTwelveModelAFrontierState292 degreeTwelveModelAFlatFrontierState292
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState293 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState293_eq_flat :
    degreeTwelveModelAFrontierState293 = degreeTwelveModelAFlatFrontierState293 := by
  unfold degreeTwelveModelAFrontierState293 degreeTwelveModelAFlatFrontierState293
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState294 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 10), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState294_eq_flat :
    degreeTwelveModelAFrontierState294 = degreeTwelveModelAFlatFrontierState294 := by
  unfold degreeTwelveModelAFrontierState294 degreeTwelveModelAFlatFrontierState294
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState295 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (4, 5), (3, 10), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState295_eq_flat :
    degreeTwelveModelAFrontierState295 = degreeTwelveModelAFlatFrontierState295 := by
  unfold degreeTwelveModelAFrontierState295 degreeTwelveModelAFlatFrontierState295
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState296 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (4, 5), (3, 10), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState296_eq_flat :
    degreeTwelveModelAFrontierState296 = degreeTwelveModelAFlatFrontierState296 := by
  unfold degreeTwelveModelAFrontierState296 degreeTwelveModelAFlatFrontierState296
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState297 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (4, 5), (3, 10), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState297_eq_flat :
    degreeTwelveModelAFrontierState297 = degreeTwelveModelAFlatFrontierState297 := by
  unfold degreeTwelveModelAFrontierState297 degreeTwelveModelAFlatFrontierState297
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState298 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 5), (3, 11), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState298_eq_flat :
    degreeTwelveModelAFrontierState298 = degreeTwelveModelAFlatFrontierState298 := by
  unfold degreeTwelveModelAFrontierState298 degreeTwelveModelAFlatFrontierState298
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState299 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (4, 5), (3, 11), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState299_eq_flat :
    degreeTwelveModelAFrontierState299 = degreeTwelveModelAFlatFrontierState299 := by
  unfold degreeTwelveModelAFrontierState299 degreeTwelveModelAFlatFrontierState299
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState300 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (4, 5), (3, 11), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState300_eq_flat :
    degreeTwelveModelAFrontierState300 = degreeTwelveModelAFlatFrontierState300 := by
  unfold degreeTwelveModelAFrontierState300 degreeTwelveModelAFlatFrontierState300
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState301 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (4, 5), (3, 11), (1, 9), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState301_eq_flat :
    degreeTwelveModelAFrontierState301 = degreeTwelveModelAFlatFrontierState301 := by
  unfold degreeTwelveModelAFrontierState301 degreeTwelveModelAFlatFrontierState301
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState302 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState302_eq_flat :
    degreeTwelveModelAFrontierState302 = degreeTwelveModelAFlatFrontierState302 := by
  unfold degreeTwelveModelAFrontierState302 degreeTwelveModelAFlatFrontierState302
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState303 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState303_eq_flat :
    degreeTwelveModelAFrontierState303 = degreeTwelveModelAFlatFrontierState303 := by
  unfold degreeTwelveModelAFrontierState303 degreeTwelveModelAFlatFrontierState303
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState304 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState304_eq_flat :
    degreeTwelveModelAFrontierState304 = degreeTwelveModelAFlatFrontierState304 := by
  unfold degreeTwelveModelAFrontierState304 degreeTwelveModelAFlatFrontierState304
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState305 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState305_eq_flat :
    degreeTwelveModelAFrontierState305 = degreeTwelveModelAFlatFrontierState305 := by
  unfold degreeTwelveModelAFrontierState305 degreeTwelveModelAFlatFrontierState305
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState306 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState306_eq_flat :
    degreeTwelveModelAFrontierState306 = degreeTwelveModelAFlatFrontierState306 := by
  unfold degreeTwelveModelAFrontierState306 degreeTwelveModelAFlatFrontierState306
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState307 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState307_eq_flat :
    degreeTwelveModelAFrontierState307 = degreeTwelveModelAFlatFrontierState307 := by
  unfold degreeTwelveModelAFrontierState307 degreeTwelveModelAFlatFrontierState307
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState308 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState308_eq_flat :
    degreeTwelveModelAFrontierState308 = degreeTwelveModelAFlatFrontierState308 := by
  unfold degreeTwelveModelAFrontierState308 degreeTwelveModelAFlatFrontierState308
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState309 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState309_eq_flat :
    degreeTwelveModelAFrontierState309 = degreeTwelveModelAFlatFrontierState309 := by
  unfold degreeTwelveModelAFrontierState309 degreeTwelveModelAFlatFrontierState309
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState310 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState310_eq_flat :
    degreeTwelveModelAFrontierState310 = degreeTwelveModelAFlatFrontierState310 := by
  unfold degreeTwelveModelAFrontierState310 degreeTwelveModelAFlatFrontierState310
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState311 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState311_eq_flat :
    degreeTwelveModelAFrontierState311 = degreeTwelveModelAFlatFrontierState311 := by
  unfold degreeTwelveModelAFrontierState311 degreeTwelveModelAFlatFrontierState311
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState312 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 4), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState312_eq_flat :
    degreeTwelveModelAFrontierState312 = degreeTwelveModelAFlatFrontierState312 := by
  unfold degreeTwelveModelAFrontierState312 degreeTwelveModelAFlatFrontierState312
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState313 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (5, 9), (3, 4), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState313_eq_flat :
    degreeTwelveModelAFrontierState313 = degreeTwelveModelAFlatFrontierState313 := by
  unfold degreeTwelveModelAFrontierState313 degreeTwelveModelAFlatFrontierState313
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState314 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (5, 9), (3, 4), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState314_eq_flat :
    degreeTwelveModelAFrontierState314 = degreeTwelveModelAFlatFrontierState314 := by
  unfold degreeTwelveModelAFrontierState314 degreeTwelveModelAFlatFrontierState314
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState315 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (5, 9), (3, 4), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState315_eq_flat :
    degreeTwelveModelAFrontierState315 = degreeTwelveModelAFlatFrontierState315 := by
  unfold degreeTwelveModelAFrontierState315 degreeTwelveModelAFlatFrontierState315
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState316 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 4), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState316_eq_flat :
    degreeTwelveModelAFrontierState316 = degreeTwelveModelAFlatFrontierState316 := by
  unfold degreeTwelveModelAFrontierState316 degreeTwelveModelAFlatFrontierState316
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState317 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (5, 11), (3, 4), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState317_eq_flat :
    degreeTwelveModelAFrontierState317 = degreeTwelveModelAFlatFrontierState317 := by
  unfold degreeTwelveModelAFrontierState317 degreeTwelveModelAFlatFrontierState317
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState318 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (5, 11), (3, 4), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState318_eq_flat :
    degreeTwelveModelAFrontierState318 = degreeTwelveModelAFlatFrontierState318 := by
  unfold degreeTwelveModelAFrontierState318 degreeTwelveModelAFlatFrontierState318
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState319 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (5, 11), (3, 4), (1, 10), (0, 2)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState319_eq_flat :
    degreeTwelveModelAFrontierState319 = degreeTwelveModelAFlatFrontierState319 := by
  unfold degreeTwelveModelAFrontierState319 degreeTwelveModelAFlatFrontierState319
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
