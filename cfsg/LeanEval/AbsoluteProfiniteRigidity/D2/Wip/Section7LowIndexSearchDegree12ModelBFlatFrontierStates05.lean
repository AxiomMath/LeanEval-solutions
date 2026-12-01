module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates05

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelBFlatFrontierState320 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (5, 9), (4, 7), (2, 11), (1, 3), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState320_eq_flat :
    degreeTwelveModelBFrontierState320 = degreeTwelveModelBFlatFrontierState320 := by
  unfold degreeTwelveModelBFrontierState320 degreeTwelveModelBFlatFrontierState320
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState321 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (5, 7), (3, 10), (2, 9), (1, 4), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState321_eq_flat :
    degreeTwelveModelBFrontierState321 = degreeTwelveModelBFlatFrontierState321 := by
  unfold degreeTwelveModelBFrontierState321 degreeTwelveModelBFlatFrontierState321
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState322 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (5, 7), (3, 11), (2, 10), (1, 4), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState322_eq_flat :
    degreeTwelveModelBFrontierState322 = degreeTwelveModelBFlatFrontierState322 := by
  unfold degreeTwelveModelBFrontierState322 degreeTwelveModelBFlatFrontierState322
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState323 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (5, 7), (3, 9), (2, 11), (1, 4), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState323_eq_flat :
    degreeTwelveModelBFrontierState323 = degreeTwelveModelBFlatFrontierState323 := by
  unfold degreeTwelveModelBFrontierState323 degreeTwelveModelBFlatFrontierState323
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState324 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (4, 10), (3, 7), (2, 9), (1, 5), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState324_eq_flat :
    degreeTwelveModelBFrontierState324 = degreeTwelveModelBFlatFrontierState324 := by
  unfold degreeTwelveModelBFrontierState324 degreeTwelveModelBFlatFrontierState324
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState325 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (4, 11), (3, 7), (2, 10), (1, 5), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState325_eq_flat :
    degreeTwelveModelBFrontierState325 = degreeTwelveModelBFlatFrontierState325 := by
  unfold degreeTwelveModelBFrontierState325 degreeTwelveModelBFlatFrontierState325
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState326 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (4, 9), (3, 7), (2, 11), (1, 5), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState326_eq_flat :
    degreeTwelveModelBFrontierState326 = degreeTwelveModelBFlatFrontierState326 := by
  unfold degreeTwelveModelBFrontierState326 degreeTwelveModelBFlatFrontierState326
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState327 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 6), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState327_eq_flat :
    degreeTwelveModelBFrontierState327 = degreeTwelveModelBFlatFrontierState327 := by
  unfold degreeTwelveModelBFrontierState327 degreeTwelveModelBFlatFrontierState327
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState328 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (4, 9), (1, 6), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState328_eq_flat :
    degreeTwelveModelBFrontierState328 = degreeTwelveModelBFlatFrontierState328 := by
  unfold degreeTwelveModelBFrontierState328 degreeTwelveModelBFlatFrontierState328
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState329 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (4, 10), (1, 6), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState329_eq_flat :
    degreeTwelveModelBFrontierState329 = degreeTwelveModelBFlatFrontierState329 := by
  unfold degreeTwelveModelBFrontierState329 degreeTwelveModelBFlatFrontierState329
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState330 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (4, 11), (1, 6), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState330_eq_flat :
    degreeTwelveModelBFrontierState330 = degreeTwelveModelBFlatFrontierState330 := by
  unfold degreeTwelveModelBFrontierState330 degreeTwelveModelBFlatFrontierState330
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState331 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 9), (1, 6), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState331_eq_flat :
    degreeTwelveModelBFrontierState331 = degreeTwelveModelBFlatFrontierState331 := by
  unfold degreeTwelveModelBFrontierState331 degreeTwelveModelBFlatFrontierState331
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState332 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 9), (1, 6), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState332_eq_flat :
    degreeTwelveModelBFrontierState332 = degreeTwelveModelBFlatFrontierState332 := by
  unfold degreeTwelveModelBFrontierState332 degreeTwelveModelBFlatFrontierState332
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState333 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 10), (1, 6), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState333_eq_flat :
    degreeTwelveModelBFrontierState333 = degreeTwelveModelBFlatFrontierState333 := by
  unfold degreeTwelveModelBFrontierState333 degreeTwelveModelBFlatFrontierState333
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState334 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 11), (3, 10), (1, 6), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState334_eq_flat :
    degreeTwelveModelBFrontierState334 = degreeTwelveModelBFlatFrontierState334 := by
  unfold degreeTwelveModelBFrontierState334 degreeTwelveModelBFlatFrontierState334
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState335 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 11), (1, 6), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState335_eq_flat :
    degreeTwelveModelBFrontierState335 = degreeTwelveModelBFlatFrontierState335 := by
  unfold degreeTwelveModelBFrontierState335 degreeTwelveModelBFlatFrontierState335
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState336 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 11), (1, 6), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState336_eq_flat :
    degreeTwelveModelBFrontierState336 = degreeTwelveModelBFlatFrontierState336 := by
  unfold degreeTwelveModelBFrontierState336 degreeTwelveModelBFlatFrontierState336
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState337 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (5, 6), (4, 11), (2, 3), (1, 9), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState337_eq_flat :
    degreeTwelveModelBFrontierState337 = degreeTwelveModelBFlatFrontierState337 := by
  unfold degreeTwelveModelBFrontierState337 degreeTwelveModelBFlatFrontierState337
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState338 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (5, 11), (3, 6), (2, 4), (1, 9), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState338_eq_flat :
    degreeTwelveModelBFrontierState338 = degreeTwelveModelBFlatFrontierState338 := by
  unfold degreeTwelveModelBFrontierState338 degreeTwelveModelBFlatFrontierState338
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState339 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (4, 6), (3, 11), (2, 5), (1, 9), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState339_eq_flat :
    degreeTwelveModelBFrontierState339 = degreeTwelveModelBFlatFrontierState339 := by
  unfold degreeTwelveModelBFrontierState339 degreeTwelveModelBFlatFrontierState339
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState340 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (5, 6), (4, 9), (2, 3), (1, 10), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState340_eq_flat :
    degreeTwelveModelBFrontierState340 = degreeTwelveModelBFlatFrontierState340 := by
  unfold degreeTwelveModelBFrontierState340 degreeTwelveModelBFlatFrontierState340
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState341 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (5, 9), (3, 6), (2, 4), (1, 10), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState341_eq_flat :
    degreeTwelveModelBFrontierState341 = degreeTwelveModelBFlatFrontierState341 := by
  unfold degreeTwelveModelBFrontierState341 degreeTwelveModelBFlatFrontierState341
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState342 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (4, 6), (3, 9), (2, 5), (1, 10), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState342_eq_flat :
    degreeTwelveModelBFrontierState342 = degreeTwelveModelBFlatFrontierState342 := by
  unfold degreeTwelveModelBFrontierState342 degreeTwelveModelBFlatFrontierState342
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState343 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (5, 6), (4, 10), (2, 3), (1, 11), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState343_eq_flat :
    degreeTwelveModelBFrontierState343 = degreeTwelveModelBFlatFrontierState343 := by
  unfold degreeTwelveModelBFrontierState343 degreeTwelveModelBFlatFrontierState343
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState344 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (5, 10), (3, 6), (2, 4), (1, 11), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState344_eq_flat :
    degreeTwelveModelBFrontierState344 = degreeTwelveModelBFlatFrontierState344 := by
  unfold degreeTwelveModelBFrontierState344 degreeTwelveModelBFlatFrontierState344
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState345 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (4, 6), (3, 10), (2, 5), (1, 11), (0, 8)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState345_eq_flat :
    degreeTwelveModelBFrontierState345 = degreeTwelveModelBFlatFrontierState345 := by
  unfold degreeTwelveModelBFrontierState345 degreeTwelveModelBFlatFrontierState345
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState346 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 11), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState346_eq_flat :
    degreeTwelveModelBFrontierState346 = degreeTwelveModelBFlatFrontierState346 := by
  unfold degreeTwelveModelBFrontierState346 degreeTwelveModelBFlatFrontierState346
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState347 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (2, 11), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState347_eq_flat :
    degreeTwelveModelBFrontierState347 = degreeTwelveModelBFlatFrontierState347 := by
  unfold degreeTwelveModelBFrontierState347 degreeTwelveModelBFlatFrontierState347
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState348 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (2, 11), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState348_eq_flat :
    degreeTwelveModelBFrontierState348 = degreeTwelveModelBFlatFrontierState348 := by
  unfold degreeTwelveModelBFrontierState348 degreeTwelveModelBFlatFrontierState348
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState349 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (2, 11), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState349_eq_flat :
    degreeTwelveModelBFrontierState349 = degreeTwelveModelBFlatFrontierState349 := by
  unfold degreeTwelveModelBFrontierState349 degreeTwelveModelBFlatFrontierState349
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState350 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6), (2, 11), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState350_eq_flat :
    degreeTwelveModelBFrontierState350 = degreeTwelveModelBFlatFrontierState350 := by
  unfold degreeTwelveModelBFrontierState350 degreeTwelveModelBFlatFrontierState350
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState351 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6), (2, 11), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState351_eq_flat :
    degreeTwelveModelBFrontierState351 = degreeTwelveModelBFlatFrontierState351 := by
  unfold degreeTwelveModelBFrontierState351 degreeTwelveModelBFlatFrontierState351
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState352 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7), (2, 11), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState352_eq_flat :
    degreeTwelveModelBFrontierState352 = degreeTwelveModelBFlatFrontierState352 := by
  unfold degreeTwelveModelBFrontierState352 degreeTwelveModelBFlatFrontierState352
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState353 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7), (2, 11), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState353_eq_flat :
    degreeTwelveModelBFrontierState353 = degreeTwelveModelBFlatFrontierState353 := by
  unfold degreeTwelveModelBFrontierState353 degreeTwelveModelBFlatFrontierState353
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState354 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8), (2, 11), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState354_eq_flat :
    degreeTwelveModelBFrontierState354 = degreeTwelveModelBFlatFrontierState354 := by
  unfold degreeTwelveModelBFrontierState354 degreeTwelveModelBFlatFrontierState354
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState355 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8), (2, 11), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState355_eq_flat :
    degreeTwelveModelBFrontierState355 = degreeTwelveModelBFlatFrontierState355 := by
  unfold degreeTwelveModelBFrontierState355 degreeTwelveModelBFlatFrontierState355
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState356 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (5, 7), (4, 11), (2, 6), (1, 3), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState356_eq_flat :
    degreeTwelveModelBFrontierState356 = degreeTwelveModelBFlatFrontierState356 := by
  unfold degreeTwelveModelBFrontierState356 degreeTwelveModelBFlatFrontierState356
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState357 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (5, 8), (4, 11), (2, 7), (1, 3), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState357_eq_flat :
    degreeTwelveModelBFrontierState357 = degreeTwelveModelBFlatFrontierState357 := by
  unfold degreeTwelveModelBFrontierState357 degreeTwelveModelBFlatFrontierState357
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState358 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (5, 6), (4, 11), (2, 8), (1, 3), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState358_eq_flat :
    degreeTwelveModelBFrontierState358 = degreeTwelveModelBFlatFrontierState358 := by
  unfold degreeTwelveModelBFrontierState358 degreeTwelveModelBFlatFrontierState358
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState359 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (5, 11), (3, 7), (2, 6), (1, 4), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState359_eq_flat :
    degreeTwelveModelBFrontierState359 = degreeTwelveModelBFlatFrontierState359 := by
  unfold degreeTwelveModelBFrontierState359 degreeTwelveModelBFlatFrontierState359
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState360 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (5, 11), (3, 8), (2, 7), (1, 4), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState360_eq_flat :
    degreeTwelveModelBFrontierState360 = degreeTwelveModelBFlatFrontierState360 := by
  unfold degreeTwelveModelBFrontierState360 degreeTwelveModelBFlatFrontierState360
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState361 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (5, 11), (3, 6), (2, 8), (1, 4), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState361_eq_flat :
    degreeTwelveModelBFrontierState361 = degreeTwelveModelBFlatFrontierState361 := by
  unfold degreeTwelveModelBFrontierState361 degreeTwelveModelBFlatFrontierState361
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState362 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (4, 7), (3, 11), (2, 6), (1, 5), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState362_eq_flat :
    degreeTwelveModelBFrontierState362 = degreeTwelveModelBFlatFrontierState362 := by
  unfold degreeTwelveModelBFrontierState362 degreeTwelveModelBFlatFrontierState362
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState363 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (4, 8), (3, 11), (2, 7), (1, 5), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState363_eq_flat :
    degreeTwelveModelBFrontierState363 = degreeTwelveModelBFlatFrontierState363 := by
  unfold degreeTwelveModelBFrontierState363 degreeTwelveModelBFlatFrontierState363
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState364 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (4, 6), (3, 11), (2, 8), (1, 5), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState364_eq_flat :
    degreeTwelveModelBFrontierState364 = degreeTwelveModelBFlatFrontierState364 := by
  unfold degreeTwelveModelBFrontierState364 degreeTwelveModelBFlatFrontierState364
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState365 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (5, 10), (4, 8), (2, 3), (1, 6), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState365_eq_flat :
    degreeTwelveModelBFrontierState365 = degreeTwelveModelBFlatFrontierState365 := by
  unfold degreeTwelveModelBFrontierState365 degreeTwelveModelBFlatFrontierState365
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState366 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (5, 8), (3, 10), (2, 4), (1, 6), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState366_eq_flat :
    degreeTwelveModelBFrontierState366 = degreeTwelveModelBFlatFrontierState366 := by
  unfold degreeTwelveModelBFrontierState366 degreeTwelveModelBFlatFrontierState366
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState367 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (4, 10), (3, 8), (2, 5), (1, 6), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState367_eq_flat :
    degreeTwelveModelBFrontierState367 = degreeTwelveModelBFlatFrontierState367 := by
  unfold degreeTwelveModelBFrontierState367 degreeTwelveModelBFlatFrontierState367
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState368 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (5, 10), (4, 6), (2, 3), (1, 7), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState368_eq_flat :
    degreeTwelveModelBFrontierState368 = degreeTwelveModelBFlatFrontierState368 := by
  unfold degreeTwelveModelBFrontierState368 degreeTwelveModelBFlatFrontierState368
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState369 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (5, 6), (3, 10), (2, 4), (1, 7), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState369_eq_flat :
    degreeTwelveModelBFrontierState369 = degreeTwelveModelBFlatFrontierState369 := by
  unfold degreeTwelveModelBFrontierState369 degreeTwelveModelBFlatFrontierState369
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState370 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (4, 10), (3, 6), (2, 5), (1, 7), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState370_eq_flat :
    degreeTwelveModelBFrontierState370 = degreeTwelveModelBFlatFrontierState370 := by
  unfold degreeTwelveModelBFrontierState370 degreeTwelveModelBFlatFrontierState370
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState371 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (5, 10), (4, 7), (2, 3), (1, 8), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState371_eq_flat :
    degreeTwelveModelBFrontierState371 = degreeTwelveModelBFlatFrontierState371 := by
  unfold degreeTwelveModelBFrontierState371 degreeTwelveModelBFlatFrontierState371
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState372 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (5, 7), (3, 10), (2, 4), (1, 8), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState372_eq_flat :
    degreeTwelveModelBFrontierState372 = degreeTwelveModelBFlatFrontierState372 := by
  unfold degreeTwelveModelBFrontierState372 degreeTwelveModelBFlatFrontierState372
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState373 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (4, 10), (3, 7), (2, 5), (1, 8), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState373_eq_flat :
    degreeTwelveModelBFrontierState373 = degreeTwelveModelBFlatFrontierState373 := by
  unfold degreeTwelveModelBFrontierState373 degreeTwelveModelBFlatFrontierState373
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState374 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 10), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState374_eq_flat :
    degreeTwelveModelBFrontierState374 = degreeTwelveModelBFlatFrontierState374 := by
  unfold degreeTwelveModelBFrontierState374 degreeTwelveModelBFlatFrontierState374
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState375 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (1, 10), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState375_eq_flat :
    degreeTwelveModelBFrontierState375 = degreeTwelveModelBFlatFrontierState375 := by
  unfold degreeTwelveModelBFrontierState375 degreeTwelveModelBFlatFrontierState375
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState376 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (1, 10), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState376_eq_flat :
    degreeTwelveModelBFrontierState376 = degreeTwelveModelBFlatFrontierState376 := by
  unfold degreeTwelveModelBFrontierState376 degreeTwelveModelBFlatFrontierState376
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState377 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (1, 10), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState377_eq_flat :
    degreeTwelveModelBFrontierState377 = degreeTwelveModelBFlatFrontierState377 := by
  unfold degreeTwelveModelBFrontierState377 degreeTwelveModelBFlatFrontierState377
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState378 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6), (1, 10), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState378_eq_flat :
    degreeTwelveModelBFrontierState378 = degreeTwelveModelBFlatFrontierState378 := by
  unfold degreeTwelveModelBFrontierState378 degreeTwelveModelBFlatFrontierState378
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState379 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6), (1, 10), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState379_eq_flat :
    degreeTwelveModelBFrontierState379 = degreeTwelveModelBFlatFrontierState379 := by
  unfold degreeTwelveModelBFrontierState379 degreeTwelveModelBFlatFrontierState379
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState380 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7), (1, 10), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState380_eq_flat :
    degreeTwelveModelBFrontierState380 = degreeTwelveModelBFlatFrontierState380 := by
  unfold degreeTwelveModelBFrontierState380 degreeTwelveModelBFlatFrontierState380
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState381 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7), (1, 10), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState381_eq_flat :
    degreeTwelveModelBFrontierState381 = degreeTwelveModelBFlatFrontierState381 := by
  unfold degreeTwelveModelBFrontierState381 degreeTwelveModelBFlatFrontierState381
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState382 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8), (1, 10), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState382_eq_flat :
    degreeTwelveModelBFrontierState382 = degreeTwelveModelBFlatFrontierState382 := by
  unfold degreeTwelveModelBFrontierState382 degreeTwelveModelBFlatFrontierState382
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState383 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8), (1, 10), (0, 9)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState383_eq_flat :
    degreeTwelveModelBFrontierState383 = degreeTwelveModelBFlatFrontierState383 := by
  unfold degreeTwelveModelBFrontierState383 degreeTwelveModelBFlatFrontierState383
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
