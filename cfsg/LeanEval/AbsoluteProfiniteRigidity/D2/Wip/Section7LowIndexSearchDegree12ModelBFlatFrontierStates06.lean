module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierStates06

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelBFlatFrontierState384 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 9), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState384_eq_flat :
    degreeTwelveModelBFrontierState384 = degreeTwelveModelBFlatFrontierState384 := by
  unfold degreeTwelveModelBFrontierState384 degreeTwelveModelBFlatFrontierState384
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState385 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (2, 9), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState385_eq_flat :
    degreeTwelveModelBFrontierState385 = degreeTwelveModelBFlatFrontierState385 := by
  unfold degreeTwelveModelBFrontierState385 degreeTwelveModelBFlatFrontierState385
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState386 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (2, 9), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState386_eq_flat :
    degreeTwelveModelBFrontierState386 = degreeTwelveModelBFlatFrontierState386 := by
  unfold degreeTwelveModelBFrontierState386 degreeTwelveModelBFlatFrontierState386
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState387 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (2, 9), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState387_eq_flat :
    degreeTwelveModelBFrontierState387 = degreeTwelveModelBFlatFrontierState387 := by
  unfold degreeTwelveModelBFrontierState387 degreeTwelveModelBFlatFrontierState387
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState388 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6), (2, 9), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState388_eq_flat :
    degreeTwelveModelBFrontierState388 = degreeTwelveModelBFlatFrontierState388 := by
  unfold degreeTwelveModelBFrontierState388 degreeTwelveModelBFlatFrontierState388
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState389 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6), (2, 9), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState389_eq_flat :
    degreeTwelveModelBFrontierState389 = degreeTwelveModelBFlatFrontierState389 := by
  unfold degreeTwelveModelBFrontierState389 degreeTwelveModelBFlatFrontierState389
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState390 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7), (2, 9), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState390_eq_flat :
    degreeTwelveModelBFrontierState390 = degreeTwelveModelBFlatFrontierState390 := by
  unfold degreeTwelveModelBFrontierState390 degreeTwelveModelBFlatFrontierState390
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState391 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7), (2, 9), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState391_eq_flat :
    degreeTwelveModelBFrontierState391 = degreeTwelveModelBFlatFrontierState391 := by
  unfold degreeTwelveModelBFrontierState391 degreeTwelveModelBFlatFrontierState391
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState392 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8), (2, 9), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState392_eq_flat :
    degreeTwelveModelBFrontierState392 = degreeTwelveModelBFlatFrontierState392 := by
  unfold degreeTwelveModelBFrontierState392 degreeTwelveModelBFlatFrontierState392
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState393 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8), (2, 9), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState393_eq_flat :
    degreeTwelveModelBFrontierState393 = degreeTwelveModelBFlatFrontierState393 := by
  unfold degreeTwelveModelBFrontierState393 degreeTwelveModelBFlatFrontierState393
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState394 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (5, 7), (4, 9), (2, 6), (1, 3), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState394_eq_flat :
    degreeTwelveModelBFrontierState394 = degreeTwelveModelBFlatFrontierState394 := by
  unfold degreeTwelveModelBFrontierState394 degreeTwelveModelBFlatFrontierState394
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState395 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (5, 8), (4, 9), (2, 7), (1, 3), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState395_eq_flat :
    degreeTwelveModelBFrontierState395 = degreeTwelveModelBFlatFrontierState395 := by
  unfold degreeTwelveModelBFrontierState395 degreeTwelveModelBFlatFrontierState395
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState396 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (5, 6), (4, 9), (2, 8), (1, 3), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState396_eq_flat :
    degreeTwelveModelBFrontierState396 = degreeTwelveModelBFlatFrontierState396 := by
  unfold degreeTwelveModelBFrontierState396 degreeTwelveModelBFlatFrontierState396
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState397 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (5, 9), (3, 7), (2, 6), (1, 4), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState397_eq_flat :
    degreeTwelveModelBFrontierState397 = degreeTwelveModelBFlatFrontierState397 := by
  unfold degreeTwelveModelBFrontierState397 degreeTwelveModelBFlatFrontierState397
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState398 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (5, 9), (3, 8), (2, 7), (1, 4), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState398_eq_flat :
    degreeTwelveModelBFrontierState398 = degreeTwelveModelBFlatFrontierState398 := by
  unfold degreeTwelveModelBFrontierState398 degreeTwelveModelBFlatFrontierState398
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState399 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (5, 9), (3, 6), (2, 8), (1, 4), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState399_eq_flat :
    degreeTwelveModelBFrontierState399 = degreeTwelveModelBFlatFrontierState399 := by
  unfold degreeTwelveModelBFrontierState399 degreeTwelveModelBFlatFrontierState399
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState400 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 11), (4, 7), (3, 9), (2, 6), (1, 5), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState400_eq_flat :
    degreeTwelveModelBFrontierState400 = degreeTwelveModelBFlatFrontierState400 := by
  unfold degreeTwelveModelBFrontierState400 degreeTwelveModelBFlatFrontierState400
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState401 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 11), (4, 8), (3, 9), (2, 7), (1, 5), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState401_eq_flat :
    degreeTwelveModelBFrontierState401 = degreeTwelveModelBFlatFrontierState401 := by
  unfold degreeTwelveModelBFrontierState401 degreeTwelveModelBFlatFrontierState401
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState402 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 11), (4, 6), (3, 9), (2, 8), (1, 5), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState402_eq_flat :
    degreeTwelveModelBFrontierState402 = degreeTwelveModelBFlatFrontierState402 := by
  unfold degreeTwelveModelBFrontierState402 degreeTwelveModelBFlatFrontierState402
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState403 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (5, 11), (4, 8), (2, 3), (1, 6), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState403_eq_flat :
    degreeTwelveModelBFrontierState403 = degreeTwelveModelBFlatFrontierState403 := by
  unfold degreeTwelveModelBFrontierState403 degreeTwelveModelBFlatFrontierState403
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState404 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (5, 8), (3, 11), (2, 4), (1, 6), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState404_eq_flat :
    degreeTwelveModelBFrontierState404 = degreeTwelveModelBFlatFrontierState404 := by
  unfold degreeTwelveModelBFrontierState404 degreeTwelveModelBFlatFrontierState404
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState405 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (4, 11), (3, 8), (2, 5), (1, 6), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState405_eq_flat :
    degreeTwelveModelBFrontierState405 = degreeTwelveModelBFlatFrontierState405 := by
  unfold degreeTwelveModelBFrontierState405 degreeTwelveModelBFlatFrontierState405
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState406 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (5, 11), (4, 6), (2, 3), (1, 7), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState406_eq_flat :
    degreeTwelveModelBFrontierState406 = degreeTwelveModelBFlatFrontierState406 := by
  unfold degreeTwelveModelBFrontierState406 degreeTwelveModelBFlatFrontierState406
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState407 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (5, 6), (3, 11), (2, 4), (1, 7), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState407_eq_flat :
    degreeTwelveModelBFrontierState407 = degreeTwelveModelBFlatFrontierState407 := by
  unfold degreeTwelveModelBFrontierState407 degreeTwelveModelBFlatFrontierState407
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState408 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (4, 11), (3, 6), (2, 5), (1, 7), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState408_eq_flat :
    degreeTwelveModelBFrontierState408 = degreeTwelveModelBFlatFrontierState408 := by
  unfold degreeTwelveModelBFrontierState408 degreeTwelveModelBFlatFrontierState408
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState409 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (5, 11), (4, 7), (2, 3), (1, 8), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState409_eq_flat :
    degreeTwelveModelBFrontierState409 = degreeTwelveModelBFlatFrontierState409 := by
  unfold degreeTwelveModelBFrontierState409 degreeTwelveModelBFlatFrontierState409
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState410 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (5, 7), (3, 11), (2, 4), (1, 8), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState410_eq_flat :
    degreeTwelveModelBFrontierState410 = degreeTwelveModelBFlatFrontierState410 := by
  unfold degreeTwelveModelBFrontierState410 degreeTwelveModelBFlatFrontierState410
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState411 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (4, 11), (3, 7), (2, 5), (1, 8), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState411_eq_flat :
    degreeTwelveModelBFrontierState411 = degreeTwelveModelBFlatFrontierState411 := by
  unfold degreeTwelveModelBFrontierState411 degreeTwelveModelBFlatFrontierState411
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState412 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 11), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState412_eq_flat :
    degreeTwelveModelBFrontierState412 = degreeTwelveModelBFlatFrontierState412 := by
  unfold degreeTwelveModelBFrontierState412 degreeTwelveModelBFlatFrontierState412
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState413 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (1, 11), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState413_eq_flat :
    degreeTwelveModelBFrontierState413 = degreeTwelveModelBFlatFrontierState413 := by
  unfold degreeTwelveModelBFrontierState413 degreeTwelveModelBFlatFrontierState413
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState414 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (1, 11), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState414_eq_flat :
    degreeTwelveModelBFrontierState414 = degreeTwelveModelBFlatFrontierState414 := by
  unfold degreeTwelveModelBFrontierState414 degreeTwelveModelBFlatFrontierState414
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState415 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (1, 11), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState415_eq_flat :
    degreeTwelveModelBFrontierState415 = degreeTwelveModelBFlatFrontierState415 := by
  unfold degreeTwelveModelBFrontierState415 degreeTwelveModelBFlatFrontierState415
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState416 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6), (1, 11), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState416_eq_flat :
    degreeTwelveModelBFrontierState416 = degreeTwelveModelBFlatFrontierState416 := by
  unfold degreeTwelveModelBFrontierState416 degreeTwelveModelBFlatFrontierState416
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState417 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6), (1, 11), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState417_eq_flat :
    degreeTwelveModelBFrontierState417 = degreeTwelveModelBFlatFrontierState417 := by
  unfold degreeTwelveModelBFrontierState417 degreeTwelveModelBFlatFrontierState417
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState418 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7), (1, 11), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState418_eq_flat :
    degreeTwelveModelBFrontierState418 = degreeTwelveModelBFlatFrontierState418 := by
  unfold degreeTwelveModelBFrontierState418 degreeTwelveModelBFlatFrontierState418
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState419 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7), (1, 11), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState419_eq_flat :
    degreeTwelveModelBFrontierState419 = degreeTwelveModelBFlatFrontierState419 := by
  unfold degreeTwelveModelBFrontierState419 degreeTwelveModelBFlatFrontierState419
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState420 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8), (1, 11), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState420_eq_flat :
    degreeTwelveModelBFrontierState420 = degreeTwelveModelBFlatFrontierState420 := by
  unfold degreeTwelveModelBFrontierState420 degreeTwelveModelBFlatFrontierState420
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState421 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8), (1, 11), (0, 10)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState421_eq_flat :
    degreeTwelveModelBFrontierState421 = degreeTwelveModelBFlatFrontierState421 := by
  unfold degreeTwelveModelBFrontierState421 degreeTwelveModelBFlatFrontierState421
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState422 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 10), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState422_eq_flat :
    degreeTwelveModelBFrontierState422 = degreeTwelveModelBFlatFrontierState422 := by
  unfold degreeTwelveModelBFrontierState422 degreeTwelveModelBFlatFrontierState422
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState423 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (4, 6), (2, 10), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState423_eq_flat :
    degreeTwelveModelBFrontierState423 = degreeTwelveModelBFlatFrontierState423 := by
  unfold degreeTwelveModelBFrontierState423 degreeTwelveModelBFlatFrontierState423
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState424 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (4, 7), (2, 10), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState424_eq_flat :
    degreeTwelveModelBFrontierState424 = degreeTwelveModelBFlatFrontierState424 := by
  unfold degreeTwelveModelBFrontierState424 degreeTwelveModelBFlatFrontierState424
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState425 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (4, 8), (2, 10), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState425_eq_flat :
    degreeTwelveModelBFrontierState425 = degreeTwelveModelBFlatFrontierState425 := by
  unfold degreeTwelveModelBFrontierState425 degreeTwelveModelBFlatFrontierState425
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState426 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 8), (3, 6), (2, 10), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState426_eq_flat :
    degreeTwelveModelBFrontierState426 = degreeTwelveModelBFlatFrontierState426 := by
  unfold degreeTwelveModelBFrontierState426 degreeTwelveModelBFlatFrontierState426
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState427 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 7), (3, 6), (2, 10), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState427_eq_flat :
    degreeTwelveModelBFrontierState427 = degreeTwelveModelBFlatFrontierState427 := by
  unfold degreeTwelveModelBFrontierState427 degreeTwelveModelBFlatFrontierState427
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState428 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 6), (3, 7), (2, 10), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState428_eq_flat :
    degreeTwelveModelBFrontierState428 = degreeTwelveModelBFlatFrontierState428 := by
  unfold degreeTwelveModelBFrontierState428 degreeTwelveModelBFlatFrontierState428
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState429 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 8), (3, 7), (2, 10), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState429_eq_flat :
    degreeTwelveModelBFrontierState429 = degreeTwelveModelBFlatFrontierState429 := by
  unfold degreeTwelveModelBFrontierState429 degreeTwelveModelBFlatFrontierState429
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState430 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 7), (3, 8), (2, 10), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState430_eq_flat :
    degreeTwelveModelBFrontierState430 = degreeTwelveModelBFlatFrontierState430 := by
  unfold degreeTwelveModelBFrontierState430 degreeTwelveModelBFlatFrontierState430
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState431 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 6), (3, 8), (2, 10), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState431_eq_flat :
    degreeTwelveModelBFrontierState431 = degreeTwelveModelBFlatFrontierState431 := by
  unfold degreeTwelveModelBFrontierState431 degreeTwelveModelBFlatFrontierState431
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState432 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (5, 7), (4, 10), (2, 6), (1, 3), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState432_eq_flat :
    degreeTwelveModelBFrontierState432 = degreeTwelveModelBFlatFrontierState432 := by
  unfold degreeTwelveModelBFrontierState432 degreeTwelveModelBFlatFrontierState432
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState433 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (5, 8), (4, 10), (2, 7), (1, 3), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState433_eq_flat :
    degreeTwelveModelBFrontierState433 = degreeTwelveModelBFlatFrontierState433 := by
  unfold degreeTwelveModelBFrontierState433 degreeTwelveModelBFlatFrontierState433
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState434 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (5, 6), (4, 10), (2, 8), (1, 3), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState434_eq_flat :
    degreeTwelveModelBFrontierState434 = degreeTwelveModelBFlatFrontierState434 := by
  unfold degreeTwelveModelBFrontierState434 degreeTwelveModelBFlatFrontierState434
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState435 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (5, 10), (3, 7), (2, 6), (1, 4), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState435_eq_flat :
    degreeTwelveModelBFrontierState435 = degreeTwelveModelBFlatFrontierState435 := by
  unfold degreeTwelveModelBFrontierState435 degreeTwelveModelBFlatFrontierState435
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState436 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (5, 10), (3, 8), (2, 7), (1, 4), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState436_eq_flat :
    degreeTwelveModelBFrontierState436 = degreeTwelveModelBFlatFrontierState436 := by
  unfold degreeTwelveModelBFrontierState436 degreeTwelveModelBFlatFrontierState436
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState437 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (5, 10), (3, 6), (2, 8), (1, 4), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState437_eq_flat :
    degreeTwelveModelBFrontierState437 = degreeTwelveModelBFlatFrontierState437 := by
  unfold degreeTwelveModelBFrontierState437 degreeTwelveModelBFlatFrontierState437
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState438 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 9), (4, 7), (3, 10), (2, 6), (1, 5), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState438_eq_flat :
    degreeTwelveModelBFrontierState438 = degreeTwelveModelBFlatFrontierState438 := by
  unfold degreeTwelveModelBFrontierState438 degreeTwelveModelBFlatFrontierState438
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState439 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 9), (4, 8), (3, 10), (2, 7), (1, 5), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState439_eq_flat :
    degreeTwelveModelBFrontierState439 = degreeTwelveModelBFlatFrontierState439 := by
  unfold degreeTwelveModelBFrontierState439 degreeTwelveModelBFlatFrontierState439
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState440 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 9), (4, 6), (3, 10), (2, 8), (1, 5), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState440_eq_flat :
    degreeTwelveModelBFrontierState440 = degreeTwelveModelBFlatFrontierState440 := by
  unfold degreeTwelveModelBFrontierState440 degreeTwelveModelBFlatFrontierState440
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState441 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (5, 9), (4, 8), (2, 3), (1, 6), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState441_eq_flat :
    degreeTwelveModelBFrontierState441 = degreeTwelveModelBFlatFrontierState441 := by
  unfold degreeTwelveModelBFrontierState441 degreeTwelveModelBFlatFrontierState441
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState442 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (5, 8), (3, 9), (2, 4), (1, 6), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState442_eq_flat :
    degreeTwelveModelBFrontierState442 = degreeTwelveModelBFlatFrontierState442 := by
  unfold degreeTwelveModelBFrontierState442 degreeTwelveModelBFlatFrontierState442
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState443 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(7, 10), (4, 9), (3, 8), (2, 5), (1, 6), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState443_eq_flat :
    degreeTwelveModelBFrontierState443 = degreeTwelveModelBFlatFrontierState443 := by
  unfold degreeTwelveModelBFrontierState443 degreeTwelveModelBFlatFrontierState443
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState444 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (5, 9), (4, 6), (2, 3), (1, 7), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState444_eq_flat :
    degreeTwelveModelBFrontierState444 = degreeTwelveModelBFlatFrontierState444 := by
  unfold degreeTwelveModelBFrontierState444 degreeTwelveModelBFlatFrontierState444
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState445 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (5, 6), (3, 9), (2, 4), (1, 7), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState445_eq_flat :
    degreeTwelveModelBFrontierState445 = degreeTwelveModelBFlatFrontierState445 := by
  unfold degreeTwelveModelBFrontierState445 degreeTwelveModelBFlatFrontierState445
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState446 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(8, 10), (4, 9), (3, 6), (2, 5), (1, 7), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState446_eq_flat :
    degreeTwelveModelBFrontierState446 = degreeTwelveModelBFlatFrontierState446 := by
  unfold degreeTwelveModelBFrontierState446 degreeTwelveModelBFlatFrontierState446
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelBFlatFrontierState447 : InvolutionFrontierState 12 :=
  ⟨7, [], degreeTwelveFirstMatchEquiv [(6, 10), (5, 9), (4, 7), (2, 3), (1, 8), (0, 11)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelB_frontierState447_eq_flat :
    degreeTwelveModelBFrontierState447 = degreeTwelveModelBFlatFrontierState447 := by
  unfold degreeTwelveModelBFrontierState447 degreeTwelveModelBFlatFrontierState447
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
