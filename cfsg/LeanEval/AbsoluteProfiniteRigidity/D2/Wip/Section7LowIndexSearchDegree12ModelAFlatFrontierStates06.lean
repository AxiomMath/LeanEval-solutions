module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexDegree12FlatMatching
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierStates06

@[expose] public section

namespace Submission.Section7LowIndexSearch

noncomputable section

def degreeTwelveModelAFlatFrontierState384 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState384_eq_flat :
    degreeTwelveModelAFrontierState384 = degreeTwelveModelAFlatFrontierState384 := by
  unfold degreeTwelveModelAFrontierState384 degreeTwelveModelAFlatFrontierState384
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState385 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState385_eq_flat :
    degreeTwelveModelAFrontierState385 = degreeTwelveModelAFlatFrontierState385 := by
  unfold degreeTwelveModelAFrontierState385 degreeTwelveModelAFlatFrontierState385
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState386 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState386_eq_flat :
    degreeTwelveModelAFrontierState386 = degreeTwelveModelAFlatFrontierState386 := by
  unfold degreeTwelveModelAFrontierState386 degreeTwelveModelAFlatFrontierState386
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState387 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState387_eq_flat :
    degreeTwelveModelAFrontierState387 = degreeTwelveModelAFlatFrontierState387 := by
  unfold degreeTwelveModelAFrontierState387 degreeTwelveModelAFlatFrontierState387
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState388 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState388_eq_flat :
    degreeTwelveModelAFrontierState388 = degreeTwelveModelAFlatFrontierState388 := by
  unfold degreeTwelveModelAFrontierState388 degreeTwelveModelAFlatFrontierState388
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState389 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState389_eq_flat :
    degreeTwelveModelAFrontierState389 = degreeTwelveModelAFlatFrontierState389 := by
  unfold degreeTwelveModelAFrontierState389 degreeTwelveModelAFlatFrontierState389
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState390 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState390_eq_flat :
    degreeTwelveModelAFrontierState390 = degreeTwelveModelAFlatFrontierState390 := by
  unfold degreeTwelveModelAFrontierState390 degreeTwelveModelAFlatFrontierState390
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState391 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (2, 5), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState391_eq_flat :
    degreeTwelveModelAFrontierState391 = degreeTwelveModelAFlatFrontierState391 := by
  unfold degreeTwelveModelAFrontierState391 degreeTwelveModelAFlatFrontierState391
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState392 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState392_eq_flat :
    degreeTwelveModelAFrontierState392 = degreeTwelveModelAFlatFrontierState392 := by
  unfold degreeTwelveModelAFrontierState392 degreeTwelveModelAFlatFrontierState392
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState393 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState393_eq_flat :
    degreeTwelveModelAFrontierState393 = degreeTwelveModelAFlatFrontierState393 := by
  unfold degreeTwelveModelAFrontierState393 degreeTwelveModelAFlatFrontierState393
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState394 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState394_eq_flat :
    degreeTwelveModelAFrontierState394 = degreeTwelveModelAFlatFrontierState394 := by
  unfold degreeTwelveModelAFrontierState394 degreeTwelveModelAFlatFrontierState394
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState395 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState395_eq_flat :
    degreeTwelveModelAFrontierState395 = degreeTwelveModelAFlatFrontierState395 := by
  unfold degreeTwelveModelAFrontierState395 degreeTwelveModelAFlatFrontierState395
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState396 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState396_eq_flat :
    degreeTwelveModelAFrontierState396 = degreeTwelveModelAFlatFrontierState396 := by
  unfold degreeTwelveModelAFrontierState396 degreeTwelveModelAFlatFrontierState396
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState397 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState397_eq_flat :
    degreeTwelveModelAFrontierState397 = degreeTwelveModelAFlatFrontierState397 := by
  unfold degreeTwelveModelAFrontierState397 degreeTwelveModelAFlatFrontierState397
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState398 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState398_eq_flat :
    degreeTwelveModelAFrontierState398 = degreeTwelveModelAFlatFrontierState398 := by
  unfold degreeTwelveModelAFrontierState398 degreeTwelveModelAFlatFrontierState398
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState399 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState399_eq_flat :
    degreeTwelveModelAFrontierState399 = degreeTwelveModelAFlatFrontierState399 := by
  unfold degreeTwelveModelAFrontierState399 degreeTwelveModelAFlatFrontierState399
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState400 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState400_eq_flat :
    degreeTwelveModelAFrontierState400 = degreeTwelveModelAFlatFrontierState400 := by
  unfold degreeTwelveModelAFrontierState400 degreeTwelveModelAFlatFrontierState400
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState401 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (1, 4), (0, 3)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState401_eq_flat :
    degreeTwelveModelAFrontierState401 = degreeTwelveModelAFlatFrontierState401 := by
  unfold degreeTwelveModelAFrontierState401 degreeTwelveModelAFlatFrontierState401
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState402 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState402_eq_flat :
    degreeTwelveModelAFrontierState402 = degreeTwelveModelAFlatFrontierState402 := by
  unfold degreeTwelveModelAFrontierState402 degreeTwelveModelAFlatFrontierState402
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState403 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState403_eq_flat :
    degreeTwelveModelAFrontierState403 = degreeTwelveModelAFlatFrontierState403 := by
  unfold degreeTwelveModelAFrontierState403 degreeTwelveModelAFlatFrontierState403
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState404 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState404_eq_flat :
    degreeTwelveModelAFrontierState404 = degreeTwelveModelAFlatFrontierState404 := by
  unfold degreeTwelveModelAFrontierState404 degreeTwelveModelAFlatFrontierState404
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState405 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState405_eq_flat :
    degreeTwelveModelAFrontierState405 = degreeTwelveModelAFlatFrontierState405 := by
  unfold degreeTwelveModelAFrontierState405 degreeTwelveModelAFlatFrontierState405
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState406 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState406_eq_flat :
    degreeTwelveModelAFrontierState406 = degreeTwelveModelAFlatFrontierState406 := by
  unfold degreeTwelveModelAFrontierState406 degreeTwelveModelAFlatFrontierState406
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState407 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState407_eq_flat :
    degreeTwelveModelAFrontierState407 = degreeTwelveModelAFlatFrontierState407 := by
  unfold degreeTwelveModelAFrontierState407 degreeTwelveModelAFlatFrontierState407
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState408 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState408_eq_flat :
    degreeTwelveModelAFrontierState408 = degreeTwelveModelAFlatFrontierState408 := by
  unfold degreeTwelveModelAFrontierState408 degreeTwelveModelAFlatFrontierState408
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState409 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState409_eq_flat :
    degreeTwelveModelAFrontierState409 = degreeTwelveModelAFlatFrontierState409 := by
  unfold degreeTwelveModelAFrontierState409 degreeTwelveModelAFlatFrontierState409
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState410 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState410_eq_flat :
    degreeTwelveModelAFrontierState410 = degreeTwelveModelAFlatFrontierState410 := by
  unfold degreeTwelveModelAFrontierState410 degreeTwelveModelAFlatFrontierState410
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState411 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (2, 3), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState411_eq_flat :
    degreeTwelveModelAFrontierState411 = degreeTwelveModelAFlatFrontierState411 := by
  unfold degreeTwelveModelAFrontierState411 degreeTwelveModelAFlatFrontierState411
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState412 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState412_eq_flat :
    degreeTwelveModelAFrontierState412 = degreeTwelveModelAFlatFrontierState412 := by
  unfold degreeTwelveModelAFrontierState412 degreeTwelveModelAFlatFrontierState412
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState413 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState413_eq_flat :
    degreeTwelveModelAFrontierState413 = degreeTwelveModelAFlatFrontierState413 := by
  unfold degreeTwelveModelAFrontierState413 degreeTwelveModelAFlatFrontierState413
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState414 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState414_eq_flat :
    degreeTwelveModelAFrontierState414 = degreeTwelveModelAFlatFrontierState414 := by
  unfold degreeTwelveModelAFrontierState414 degreeTwelveModelAFlatFrontierState414
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState415 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState415_eq_flat :
    degreeTwelveModelAFrontierState415 = degreeTwelveModelAFlatFrontierState415 := by
  unfold degreeTwelveModelAFrontierState415 degreeTwelveModelAFlatFrontierState415
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState416 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState416_eq_flat :
    degreeTwelveModelAFrontierState416 = degreeTwelveModelAFlatFrontierState416 := by
  unfold degreeTwelveModelAFrontierState416 degreeTwelveModelAFlatFrontierState416
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState417 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState417_eq_flat :
    degreeTwelveModelAFrontierState417 = degreeTwelveModelAFlatFrontierState417 := by
  unfold degreeTwelveModelAFrontierState417 degreeTwelveModelAFlatFrontierState417
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState418 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState418_eq_flat :
    degreeTwelveModelAFrontierState418 = degreeTwelveModelAFlatFrontierState418 := by
  unfold degreeTwelveModelAFrontierState418 degreeTwelveModelAFlatFrontierState418
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState419 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState419_eq_flat :
    degreeTwelveModelAFrontierState419 = degreeTwelveModelAFlatFrontierState419 := by
  unfold degreeTwelveModelAFrontierState419 degreeTwelveModelAFlatFrontierState419
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState420 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState420_eq_flat :
    degreeTwelveModelAFrontierState420 = degreeTwelveModelAFlatFrontierState420 := by
  unfold degreeTwelveModelAFrontierState420 degreeTwelveModelAFlatFrontierState420
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState421 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (1, 5), (0, 4)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState421_eq_flat :
    degreeTwelveModelAFrontierState421 = degreeTwelveModelAFlatFrontierState421 := by
  unfold degreeTwelveModelAFrontierState421 degreeTwelveModelAFlatFrontierState421
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState422 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState422_eq_flat :
    degreeTwelveModelAFrontierState422 = degreeTwelveModelAFlatFrontierState422 := by
  unfold degreeTwelveModelAFrontierState422 degreeTwelveModelAFlatFrontierState422
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState423 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState423_eq_flat :
    degreeTwelveModelAFrontierState423 = degreeTwelveModelAFlatFrontierState423 := by
  unfold degreeTwelveModelAFrontierState423 degreeTwelveModelAFlatFrontierState423
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState424 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState424_eq_flat :
    degreeTwelveModelAFrontierState424 = degreeTwelveModelAFlatFrontierState424 := by
  unfold degreeTwelveModelAFrontierState424 degreeTwelveModelAFlatFrontierState424
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState425 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState425_eq_flat :
    degreeTwelveModelAFrontierState425 = degreeTwelveModelAFlatFrontierState425 := by
  unfold degreeTwelveModelAFrontierState425 degreeTwelveModelAFlatFrontierState425
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState426 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState426_eq_flat :
    degreeTwelveModelAFrontierState426 = degreeTwelveModelAFlatFrontierState426 := by
  unfold degreeTwelveModelAFrontierState426 degreeTwelveModelAFlatFrontierState426
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState427 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState427_eq_flat :
    degreeTwelveModelAFrontierState427 = degreeTwelveModelAFlatFrontierState427 := by
  unfold degreeTwelveModelAFrontierState427 degreeTwelveModelAFlatFrontierState427
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState428 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState428_eq_flat :
    degreeTwelveModelAFrontierState428 = degreeTwelveModelAFlatFrontierState428 := by
  unfold degreeTwelveModelAFrontierState428 degreeTwelveModelAFlatFrontierState428
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState429 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState429_eq_flat :
    degreeTwelveModelAFrontierState429 = degreeTwelveModelAFlatFrontierState429 := by
  unfold degreeTwelveModelAFrontierState429 degreeTwelveModelAFlatFrontierState429
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState430 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState430_eq_flat :
    degreeTwelveModelAFrontierState430 = degreeTwelveModelAFlatFrontierState430 := by
  unfold degreeTwelveModelAFrontierState430 degreeTwelveModelAFlatFrontierState430
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState431 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (2, 4), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState431_eq_flat :
    degreeTwelveModelAFrontierState431 = degreeTwelveModelAFlatFrontierState431 := by
  unfold degreeTwelveModelAFrontierState431 degreeTwelveModelAFlatFrontierState431
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState432 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState432_eq_flat :
    degreeTwelveModelAFrontierState432 = degreeTwelveModelAFlatFrontierState432 := by
  unfold degreeTwelveModelAFrontierState432 degreeTwelveModelAFlatFrontierState432
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState433 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 9), (6, 7), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState433_eq_flat :
    degreeTwelveModelAFrontierState433 = degreeTwelveModelAFlatFrontierState433 := by
  unfold degreeTwelveModelAFrontierState433 degreeTwelveModelAFlatFrontierState433
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState434 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 10), (6, 7), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState434_eq_flat :
    degreeTwelveModelAFrontierState434 = degreeTwelveModelAFlatFrontierState434 := by
  unfold degreeTwelveModelAFrontierState434 degreeTwelveModelAFlatFrontierState434
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState435 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(8, 11), (6, 7), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState435_eq_flat :
    degreeTwelveModelAFrontierState435 = degreeTwelveModelAFlatFrontierState435 := by
  unfold degreeTwelveModelAFrontierState435 degreeTwelveModelAFlatFrontierState435
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState436 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 9), (6, 8), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState436_eq_flat :
    degreeTwelveModelAFrontierState436 = degreeTwelveModelAFlatFrontierState436 := by
  unfold degreeTwelveModelAFrontierState436 degreeTwelveModelAFlatFrontierState436
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState437 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 10), (6, 8), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState437_eq_flat :
    degreeTwelveModelAFrontierState437 = degreeTwelveModelAFlatFrontierState437 := by
  unfold degreeTwelveModelAFrontierState437 degreeTwelveModelAFlatFrontierState437
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState438 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 11), (6, 8), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState438_eq_flat :
    degreeTwelveModelAFrontierState438 = degreeTwelveModelAFlatFrontierState438 := by
  unfold degreeTwelveModelAFrontierState438 degreeTwelveModelAFlatFrontierState438
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState439 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 9), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState439_eq_flat :
    degreeTwelveModelAFrontierState439 = degreeTwelveModelAFlatFrontierState439 := by
  unfold degreeTwelveModelAFrontierState439 degreeTwelveModelAFlatFrontierState439
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState440 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 10), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState440_eq_flat :
    degreeTwelveModelAFrontierState440 = degreeTwelveModelAFlatFrontierState440 := by
  unfold degreeTwelveModelAFrontierState440 degreeTwelveModelAFlatFrontierState440
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState441 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(7, 8), (6, 11), (1, 3), (0, 5)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState441_eq_flat :
    degreeTwelveModelAFrontierState441 = degreeTwelveModelAFlatFrontierState441 := by
  unfold degreeTwelveModelAFrontierState441 degreeTwelveModelAFlatFrontierState441
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState442 : InvolutionFrontierState 12 :=
  ⟨3, [], degreeTwelveFirstMatchEquiv [(2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState442_eq_flat :
    degreeTwelveModelAFrontierState442 = degreeTwelveModelAFlatFrontierState442 := by
  unfold degreeTwelveModelAFrontierState442 degreeTwelveModelAFlatFrontierState442
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState443 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 9), (3, 4), (2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState443_eq_flat :
    degreeTwelveModelAFrontierState443 = degreeTwelveModelAFlatFrontierState443 := by
  unfold degreeTwelveModelAFrontierState443 degreeTwelveModelAFlatFrontierState443
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState444 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 10), (3, 4), (2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState444_eq_flat :
    degreeTwelveModelAFrontierState444 = degreeTwelveModelAFlatFrontierState444 := by
  unfold degreeTwelveModelAFrontierState444 degreeTwelveModelAFlatFrontierState444
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState445 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(5, 11), (3, 4), (2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState445_eq_flat :
    degreeTwelveModelAFrontierState445 = degreeTwelveModelAFlatFrontierState445 := by
  unfold degreeTwelveModelAFrontierState445 degreeTwelveModelAFlatFrontierState445
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState446 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 9), (3, 5), (2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState446_eq_flat :
    degreeTwelveModelAFrontierState446 = degreeTwelveModelAFlatFrontierState446 := by
  unfold degreeTwelveModelAFrontierState446 degreeTwelveModelAFlatFrontierState446
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

def degreeTwelveModelAFlatFrontierState447 : InvolutionFrontierState 12 :=
  ⟨5, [], degreeTwelveFirstMatchEquiv [(4, 10), (3, 5), (2, 8), (0, 6)] (by
    intro i
    fin_cases i <;> rfl)⟩

theorem degreeTwelve_modelA_frontierState447_eq_flat :
    degreeTwelveModelAFrontierState447 = degreeTwelveModelAFlatFrontierState447 := by
  unfold degreeTwelveModelAFrontierState447 degreeTwelveModelAFlatFrontierState447
  congr 1
  all_goals
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl

end

end Submission.Section7LowIndexSearch
